/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5322Mailbox.Spec.Author
import FormalizedPapers.ComputerScience.IETF.RFC5322Mailbox.Spec.Fuel

/-!
# RFC 5322 examples

Address field bodies from RFC 5322 Appendix A (the From:, To: and Cc: examples, read as
mailbox-list values) and edge cases of §3.2–§3.4 and §3.6.2, with the author domain RFC 7489 would
give them as a From: body. Each is checked by `decide +kernel`.
-/

namespace Rfc5322Test

open Rfc5322

-- A.1.1 (From:): name-addr with an unquoted display name.
example : author (cs! "John Doe <jdoe@machine.example>") = .ok (cs! "machine.example") := by
  decide +kernel

-- A.1.2 (From:): a quoted display name.
example : author (cs! "\"Joe Q. Public\" <john.q.public@example.com>") =
    .ok (cs! "example.com") := by decide +kernel

-- A.1.2 (To:): a list of three mailboxes in different domains has no single author domain.
example : mailboxList (cs! "Mary Smith <mary@x.test>, jdoe@example.org, Who? <one@y.test>") =
    some [.name (cs! "x.test"), .name (cs! "example.org"), .name (cs! "y.test")] := by
  decide +kernel
example : author (cs! "Mary Smith <mary@x.test>, jdoe@example.org, Who? <one@y.test>") =
    .multiple := by decide +kernel

-- A.1.2 (Cc:): a quoted-pair and a `;` inside a quoted display name are valid.
example : mailboxList (cs! "<boss@nil.test>, \"Giant; \\\"Big\\\" Box\" <sysservices@example.net>") =
    some [.name (cs! "nil.test"), .name (cs! "example.net")] := by decide +kernel
example : author (cs! "<boss@nil.test>, \"Giant; \\\"Big\\\" Box\" <sysservices@example.net>") =
    .multiple := by decide +kernel

-- A.1.3 (To:): a group is an `address-list` element, not a `mailbox-list` (§3.6.2).
example : author (cs! "A Group:Ed Jones <c@a.test>,joe@where.test,John <jdoe@one.test>;") =
    .invalid := by decide +kernel

-- A.5 (From:): comments, including a quoted-pair inside one, everywhere CFWS is allowed.
example : author (cs! "Pete(A nice \\) chap) <pete(his account)@silly.test(his host)>") =
    .ok (cs! "silly.test") := by decide +kernel
-- A.5 as corrected by verified erratum 2515 (no comment before the `@`, per the §3.4.1 SHOULD NOT).
example : author (cs! "Pete(A nice \\) chap) <pete@silly.test(his host)>") =
    .ok (cs! "silly.test") := by decide +kernel

-- §3.2.4 as published admits an empty quoted local part (held erratum 3135 would exclude it).
example : author (cs! "\"\"@example.com") = .ok (cs! "example.com") := by decide +kernel

-- §3.2.2: nested comments.
example : author (cs! "(a (nested) comment) bob@a.example") = .ok (cs! "a.example") := by
  decide +kernel
example : author (cs! "(a (nested comment) bob@a.example") = .invalid := by decide +kernel

-- §3.4.1: a domain literal names no DNS domain.
example : mailboxList (cs! "jdoe@[192.0.2.1]") = some [.literal (cs! "192.0.2.1")] := by
  decide +kernel
example : author (cs! "jdoe@[192.0.2.1]") = .noDomainName := by decide +kernel
example : author (cs! "a@b.example, jdoe@[192.0.2.1]") = .noDomainName := by decide +kernel

-- §3.4.1: a quoted local part.
example : author (cs! "\"john doe\"@example.com") = .ok (cs! "example.com") := by decide +kernel

-- §3.2.3: a dot-atom has no leading, trailing or doubled `.`.
example : author (cs! "john..doe@example.com") = .invalid := by decide +kernel
example : author (cs! ".john@example.com") = .invalid := by decide +kernel
example : author (cs! "john.@example.com") = .invalid := by decide +kernel
example : author (cs! "john@example.com.") = .invalid := by decide +kernel

-- §4.1 obs-phrase (a `.` in an unquoted display name) is out of scope.
example : author (cs! "Joe Q. Public <john.q.public@example.com>") = .invalid := by
  decide +kernel

-- Unterminated quoted string and comment; an unclosed angle address; an empty value.
example : author (cs! "\"Bob <bob@a.example>") = .invalid := by decide +kernel
example : author (cs! "bob@a.example (Bob") = .invalid := by decide +kernel
example : author (cs! "Bob <bob@a.example") = .invalid := by decide +kernel
example : author [] = .invalid := by decide +kernel

-- §3.2.2: folding white space between the display name and the angle address; a CRLF not
-- followed by WSP is not FWS.
example : author (cs! "Bob\r\n <bob@a.example>") = .ok (cs! "a.example") := by decide +kernel
example : author (cs! "Bob\r\n<bob@a.example>") = .invalid := by decide +kernel
-- §3.2.2: no folded line may consist of WSP only, so a fold right after a fold, and a fold at the
-- end of the field, are refused; a comment between two folds keeps both lines nonblank.
example : author (cs! "Bob\r\n \r\n <bob@a.example>") = .invalid := by decide +kernel
example : author (cs! "a@b.example\r\n ") = .invalid := by decide +kernel
example : author (cs! "Bob\r\n (c)\r\n <bob@a.example>") = .ok (cs! "a.example") := by
  decide +kernel
-- `dot-atom`, `domain-literal` and `quoted-string` each own one leading `[CFWS]`, so two folds
-- before a domain or a quoted display name are `obs-FWS`. The parser refuses them on its own (the
-- `domain` and `word` cases), before the §3.2.2 rule on WSP-only lines also refuses the field.
example : domain 20 (cs! "\r\n b.example") = some (.name (cs! "b.example"), []) := by
  decide +kernel
example : domain 20 (cs! "\r\n \r\n b.example") = none := by decide +kernel
example : word 20 (cs! "\r\n \"Bob\"") = some [] := by decide +kernel
example : word 20 (cs! "\r\n \r\n \"Bob\"") = none := by decide +kernel
example : author (cs! "a@\r\n b.example") = .ok (cs! "b.example") := by decide +kernel
example : author (cs! "a@\r\n \r\n b.example") = .invalid := by decide +kernel
example : author (cs! "a@\r\n \r\n [192.0.2.1]") = .invalid := by decide +kernel
example : author (cs! "\r\n \"Bob\" <bob@a.example>") = .ok (cs! "a.example") := by
  decide +kernel
example : author (cs! "\r\n \r\n \"Bob\" <bob@a.example>") = .invalid := by decide +kernel

-- §3.6.2 `obs-mbox-list` (an empty list element) is out of scope.
example : author (cs! "a@b.example,,c@b.example") = .invalid := by decide +kernel

-- RFC 7489 §6.6.1: several mailboxes in one domain, compared ASCII case-insensitively.
example : author (cs! "bob@a.example, carol@A.EXAMPLE") = .ok (cs! "a.example") := by
  decide +kernel

end Rfc5322Test
