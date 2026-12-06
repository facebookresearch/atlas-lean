/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Resolve

/-!
# RFC 3986 §5.2.4 and §5.4 examples

Every example of §5.4.1 (normal) and §5.4.2 (abnormal) against the base
`http://a/b/c/d;p?q`, and the two worked `remove_dot_segments` examples of
§5.2.4, checked by kernel evaluation.
-/

namespace Rfc3986UriTest.Resolution
open Rfc3986Uri
open scoped Rfc3986Uri

/-- The base URI of the RFC 3986 §5.4 examples. -/
def base : Bytes := ascii "http://a/b/c/d;p?q"
/-- A reference resolved against `base`. -/
def r (ref : String) : Bytes := resolveRef base (ascii ref)

-- §5.2.4 worked examples
example : removeDotSegments (ascii "/a/b/c/./../../g") = ascii "/a/g" := by decide +kernel
example : removeDotSegments (ascii "mid/content=5/../6") = ascii "mid/6" := by decide +kernel

-- §5.4.1 normal examples
example : r "g:h" = ascii "g:h" := by decide +kernel
example : r "g" = ascii "http://a/b/c/g" := by decide +kernel
example : r "./g" = ascii "http://a/b/c/g" := by decide +kernel
example : r "g/" = ascii "http://a/b/c/g/" := by decide +kernel
example : r "/g" = ascii "http://a/g" := by decide +kernel
example : r "//g" = ascii "http://g" := by decide +kernel
example : r "?y" = ascii "http://a/b/c/d;p?y" := by decide +kernel
example : r "g?y" = ascii "http://a/b/c/g?y" := by decide +kernel
example : r "#s" = ascii "http://a/b/c/d;p?q#s" := by decide +kernel
example : r "g#s" = ascii "http://a/b/c/g#s" := by decide +kernel
example : r "g?y#s" = ascii "http://a/b/c/g?y#s" := by decide +kernel
example : r ";x" = ascii "http://a/b/c/;x" := by decide +kernel
example : r "g;x" = ascii "http://a/b/c/g;x" := by decide +kernel
example : r "g;x?y#s" = ascii "http://a/b/c/g;x?y#s" := by decide +kernel
example : r "" = ascii "http://a/b/c/d;p?q" := by decide +kernel
example : r "." = ascii "http://a/b/c/" := by decide +kernel
example : r "./" = ascii "http://a/b/c/" := by decide +kernel
example : r ".." = ascii "http://a/b/" := by decide +kernel
example : r "../" = ascii "http://a/b/" := by decide +kernel
example : r "../g" = ascii "http://a/b/g" := by decide +kernel
example : r "../.." = ascii "http://a/" := by decide +kernel
example : r "../../" = ascii "http://a/" := by decide +kernel
example : r "../../g" = ascii "http://a/g" := by decide +kernel

-- §5.4.2 abnormal examples
example : r "../../../g" = ascii "http://a/g" := by decide +kernel
example : r "../../../../g" = ascii "http://a/g" := by decide +kernel
example : r "/./g" = ascii "http://a/g" := by decide +kernel
example : r "/../g" = ascii "http://a/g" := by decide +kernel
example : r "g." = ascii "http://a/b/c/g." := by decide +kernel
example : r ".g" = ascii "http://a/b/c/.g" := by decide +kernel
example : r "g.." = ascii "http://a/b/c/g.." := by decide +kernel
example : r "..g" = ascii "http://a/b/c/..g" := by decide +kernel
example : r "./../g" = ascii "http://a/b/g" := by decide +kernel
example : r "./g/." = ascii "http://a/b/c/g/" := by decide +kernel
example : r "g/./h" = ascii "http://a/b/c/g/h" := by decide +kernel
example : r "g/../h" = ascii "http://a/b/c/h" := by decide +kernel
example : r "g;x=1/./y" = ascii "http://a/b/c/g;x=1/y" := by decide +kernel
example : r "g;x=1/../y" = ascii "http://a/b/c/y" := by decide +kernel
example : r "g?y/./x" = ascii "http://a/b/c/g?y/./x" := by decide +kernel
example : r "g?y/../x" = ascii "http://a/b/c/g?y/../x" := by decide +kernel
example : r "g#s/./x" = ascii "http://a/b/c/g#s/./x" := by decide +kernel
example : r "g#s/../x" = ascii "http://a/b/c/g#s/../x" := by decide +kernel
example : r "http:g" = ascii "http:g" := by decide +kernel

end Rfc3986UriTest.Resolution
