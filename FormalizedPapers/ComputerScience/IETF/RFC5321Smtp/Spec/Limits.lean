/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5321Smtp.Bytes

/-!
# RFC 5321 size limits (§4.5.3.1)

"Every implementation MUST be able to receive objects of at least these
sizes." Lengths are octets.

* §4.5.3.1.1-3: local-part 64, domain 255, reverse- or forward-path 256
  (including the punctuation and element separators).
* §4.5.3.1.4: command line 512 including the command word and `<CRLF>`.
* §4.5.3.1.6: text line 1000 including `<CRLF>`, not counting the leading
  dot duplicated for transparency.
* §4.5.3.1.7: message content "MUST BE at least 64K octets".
* §4.5.3.1.8: "The minimum total number of recipients that MUST be buffered
  is 100 recipients. Rejection of messages (for excessive recipients) with
  fewer than 100 RCPT commands is a violation of this specification."
* §4.5.3.1.10: a server whose implementation limit on RCPT commands is
  exhausted "MUST use a response code of 452"; a configured site-policy
  limitation MAY use a 5yz code.
-/

namespace Smtp.Spec

/-- §4.5.3.1.1: a local-part of at least 64 octets must be accepted. -/
def minLocalPart : Nat := 64
/-- §4.5.3.1.2: a domain of at least 255 octets must be accepted. -/
def minDomain : Nat := 255
/-- §4.5.3.1.3: a reverse- or forward-path of at least 256 octets must be accepted. -/
def minPath : Nat := 256
/-- §4.5.3.1.4: a command line of at least 512 octets, `<CRLF>` included. -/
def minCommandLine : Nat := 512
/-- §4.5.3.1.6: a text line of at least 1000 octets, `<CRLF>` included. -/
def minTextLine : Nat := 1000
/-- §4.5.3.1.7: message content of at least 64K octets. -/
def minMessageContent : Nat := 65536
/-- §4.5.3.1.8: at least 100 recipients must be buffered. -/
def minRecipients : Nat := 100
/-- §4.5.3.1.10: the reply code when the implementation limit on RCPT commands is hit. -/
def tooManyRecipientsCode : Nat := 452

/-- A command line within the §4.5.3.1.4 minimum: its octets before `<CRLF>`. -/
def commandLineWithinMin (l : Bytes) : Prop := l.length + 2 ≤ minCommandLine

/-- A text line within the §4.5.3.1.6 minimum, before dot-stuffing. -/
def textLineWithinMin (l : Bytes) : Prop := l.length + 2 ≤ minTextLine

/-- A path within the §4.5.3.1.3 minimum: `<`, the content, `>`. -/
def pathWithinMin (content : Bytes) : Prop := content.length + 2 ≤ minPath

end Smtp.Spec
