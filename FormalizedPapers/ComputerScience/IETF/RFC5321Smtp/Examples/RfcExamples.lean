/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5321Smtp.Spec.Data
import FormalizedPapers.ComputerScience.IETF.RFC5321Smtp.Spec.Command
import FormalizedPapers.ComputerScience.IETF.RFC5321Smtp.Spec.Session
import FormalizedPapers.ComputerScience.IETF.RFC5321Smtp.Spec.Limits

/-! RFC 5321 examples and boundaries against the specification alone. -/

namespace SmtpTest

open Smtp Smtp.Spec

/-- Appendix D.1 mail data as sent on the wire: the line starting with a
period is unstuffed by one period. -/
example : rfcData (ascii "Blah blah blah...\r\n...etc. etc. etc.\r\n.\r\n") =
    some ([ascii "Blah blah blah...", ascii "..etc. etc. etc."], []) := by decide +kernel

/-- §4.1.1.4: with no mail data the indication follows the DATA command. -/
example : rfcData (ascii ".\r\n") = some ([], []) := by decide +kernel

/-- §4.5.2: a text line "." is sent as ".." and received as ".". -/
example : encodeData [ascii "."] = ascii "..\r\n.\r\n" := by decide +kernel
example : rfcData (ascii "..\r\n.\r\n") = some ([ascii "."], []) := by decide +kernel
example : rfcData (encodeData [ascii ".", ascii "", ascii ".x"] ++ ascii "QUIT\r\n") =
    some ([ascii ".", ascii "", ascii ".x"], ascii "QUIT\r\n") := by decide +kernel

/-- §4.1.1.4: only `<CRLF>.<CRLF>` ends the data; bare LF or CR does not. -/
example : rfcData (ascii "a\n.\nb\r\n.\r\n") = some ([ascii "a\n.\nb"], []) := by decide +kernel
example : rfcData (ascii "a\r\n.\nb\r\n.\r\n") = some ([ascii "a", ascii "\nb"], []) := by
  decide +kernel
example : rfcData (ascii "a\r.\rb\r\n.\r\n") = some ([ascii "a\r.\rb"], []) := by decide +kernel

/-- No end-of-data indication yet. -/
example : rfcData (ascii "abc\r\n") = none := by decide +kernel
example : rfcData (ascii "abc\r\n.\r") = none := by decide +kernel
example : rfcData (ascii "abc\r\n.") = none := by decide +kernel

/-- §4.1.1.3 source route syntax is a valid forward-path content. -/
example : pathContent (ascii "@hosta.int,@jkl.org:userc@d.bar.org") = true := by decide +kernel

/-- Paths and parameters from §3.3, §4.1.2 and Appendix D. -/
example : rfcMail (ascii "MAIL FROM:<Smith@bar.com>") = true := by decide +kernel
example : rfcMail (ascii "mail from:<Smith@bar.com>") = true := by decide +kernel
example : rfcMail (ascii "MAIL FROM:<>") = true := by decide +kernel
example : rfcMail (ascii "MAIL FROM:<\"Joe\\,Smith\"@example.com>") = true := by decide +kernel
example : rfcMail (ascii "MAIL FROM:<user@[192.0.2.1]> SIZE=1000 BODY=8BITMIME") = true := by
  decide +kernel
example : rfcMail (ascii "MAIL FROM: <Smith@bar.com>") = false := by decide +kernel
example : rfcMail (ascii "MAIL FROM:<Smith@bar.com> ") = false := by decide +kernel
example : rfcMail (ascii "MAIL FROM:<Smith@bar_baz.com>") = false := by decide +kernel
example : rfcMail (ascii "MAIL FROM:<a b@example.com>") = false := by decide +kernel

/-- RCPT (§4.1.1.3, §4.1.2): source routes, Postmaster in any case, no null
path, parameters after one space. -/
example : rfcRcpt (ascii "RCPT TO:<@hosta.int,@jkl.org:userc@d.bar.org>") = true := by
  decide +kernel
example : rfcRcpt (ascii "rcpt to:<postmaster>") = true := by decide +kernel
example : rfcRcpt (ascii "RCPT TO:<Postmaster@example.com>") = true := by decide +kernel
example : rfcRcpt (ascii "RCPT TO:<b@example.com> NOTIFY=NEVER") = true := by decide +kernel
example : rfcRcpt (ascii "RCPT TO:<>") = false := by decide +kernel
example : rfcRcpt (ascii "RCPT TO: <b@example.com>") = false := by decide +kernel

/-- §4.1.4 sequencing. -/
example : rfcAllows Sess.init .mail .ok .badSequence Sess.init = true := rfl
example : rfcAllows Sess.init .rset .ok .ok Sess.init = true := rfl
example : rfcAllows ⟨true, false, 0, false⟩ .rcpt .ok .badSequence ⟨true, false, 0, false⟩ = true := rfl
example : rfcAllows ⟨true, true, 2, false⟩ .ehlo .ok .ok ⟨true, false, 0, false⟩ = true := rfl
example : rfcAllows ⟨true, true, 0, false⟩ .data .ok .ok ⟨true, false, 0, false⟩ = false := rfl
/-- §4.3.2, §4.1.1.4: a DATA refused instead of 354 leaves the transaction open, one refused after
the end of data closes it, and an accepted message always closes it. -/
example : rfcAllows ⟨true, true, 1, false⟩ .data .refuse .refused ⟨true, true, 1, false⟩ = true ∧
    rfcAllows ⟨true, true, 1, false⟩ .data .refuse .refused ⟨true, false, 0, false⟩ = true := ⟨rfl, rfl⟩
example : rfcAllows ⟨true, true, 1, false⟩ .data .ok .ok ⟨true, true, 1, false⟩ = false := rfl
/-- A refused MAIL outside a transaction gets a refusal, not 503 (§4.1.4). -/
example : rfcAllows ⟨true, false, 0, false⟩ .mail .refuse .badSequence ⟨true, false, 0, false⟩ = false := rfl
example : rfcAllows ⟨true, true, 1, false⟩ .mail .refuse .badSequence ⟨true, true, 1, false⟩ = true := rfl
/-- QUIT aborts the transaction (§4.1.1.10); VRFY may get 503 before EHLO. -/
example : rfcAllows ⟨true, true, 1, false⟩ .quit .ok .closing ⟨true, true, 1, true⟩ = false := rfl
example : rfcAllows ⟨true, true, 1, false⟩ .quit .ok .closing ⟨false, false, 0, true⟩ = true := rfl
example : rfcAllows ⟨true, false, 0, true⟩ .noop .ok .ok ⟨true, false, 0, true⟩ = false := rfl

/-- §4.1.4: before EHLO, NOOP SHOULD get 250; a 503 is allowed (SHOULD, not MUST) but discouraged. -/
example : rfcAllows Sess.init .noop .ok .ok Sess.init = true ∧
    rfcAllows Sess.init .noop .ok .badSequence Sess.init = true := ⟨rfl, rfl⟩
/-- HELO inside a transaction may get 503 whatever its argument. -/
example : rfcAllows ⟨true, true, 1, false⟩ .helo .refuse .badSequence ⟨true, true, 1, false⟩ = true :=
  rfl
example : rfcAllows Sess.init .vrfy .ok .badSequence Sess.init = true := rfl
example : rfcAllows ⟨true, false, 0, false⟩ .vrfy .refuse .refused ⟨true, false, 0, false⟩ = true := rfl
example : rfcAllows ⟨true, false, 0, false⟩ .vrfy .ok .badSequence ⟨true, false, 0, false⟩ = false := rfl

/-- §4.2.2, §4.2.3: 421 may answer any command, whatever its verdict, and closes the session,
aborting any transaction: MAIL, RCPT, DATA and NOOP. -/
example : rfcAllows ⟨true, false, 0, false⟩ .mail .ok .shutdown Sess.done = true ∧
    rfcAllows ⟨true, false, 0, false⟩ .mail .ok .shutdown ⟨true, true, 0, false⟩ = false := ⟨rfl, rfl⟩
example : rfcAllows ⟨true, true, 1, false⟩ .rcpt .refuse .shutdown Sess.done = true ∧
    rfcAllows ⟨true, true, 1, false⟩ .rcpt .refuse .shutdown ⟨true, true, 1, false⟩ = false :=
  ⟨rfl, rfl⟩
example : rfcAllows ⟨true, true, 2, false⟩ .data .ok .shutdown Sess.done = true ∧
    rfcAllows ⟨true, true, 2, false⟩ .data .ok .shutdown ⟨true, false, 0, false⟩ = false := ⟨rfl, rfl⟩
example : rfcAllows Sess.init .noop .ok .shutdown Sess.done = true ∧
    rfcAllows Sess.init .noop .ok .shutdown Sess.init = false := ⟨rfl, rfl⟩
/-- RSET and QUIT may get 421 as well; nothing follows it, and other refusals do not close. -/
example : rfcAllows ⟨true, true, 1, false⟩ .rset .ok .shutdown Sess.done = true := rfl
example : rfcAllows ⟨true, true, 1, false⟩ .quit .ok .shutdown Sess.done = true := rfl
example : rfcAllows Sess.done .noop .ok .ok Sess.done = false := rfl
example : rfcAllows ⟨true, true, 1, false⟩ .rcpt .refuse .refused Sess.done = false := rfl

/-- §4.5.3.1 minima. -/
example : commandLineWithinMin (List.replicate 510 65) := by
  simp only [commandLineWithinMin, minCommandLine, List.length_replicate]; omega
example : ¬ commandLineWithinMin (List.replicate 511 65) := by
  simp only [commandLineWithinMin, minCommandLine, List.length_replicate]; omega
example : textLineWithinMin (List.replicate 998 65) := by
  simp only [textLineWithinMin, minTextLine, List.length_replicate]; omega
example : ¬ textLineWithinMin (List.replicate 999 65) := by
  simp only [textLineWithinMin, minTextLine, List.length_replicate]; omega

end SmtpTest
