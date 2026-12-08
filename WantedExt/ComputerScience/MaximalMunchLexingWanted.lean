/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.Lexing.MaximalMunch

@[expose] public section

namespace Cslib.Language.Lexing.MaximalMunch

/-- Whenever an ordered list of regular-expression and token-label rules admits a full
maximal-munch tokenization of an input, that tokenization is unique, including its labels.
Lexemes are nonempty longest matching prefixes of the remaining input, and rule order
breaks ties. Rules and labels may repeat, and regular expressions may match the empty word.

Source: D. Egolf, S. Lasser, and K. Fisher, *Verbatim: A Verified Lexer Generator*,
IEEE Security and Privacy Workshops (LangSec), 2021, §II.B–C and §V.B,
<https://doi.org/10.1109/SPW53761.2021.00022>.
Figure 1 uses string labels; §V.B proves uniqueness of the token list and unprocessed suffix.
This statement takes the suffix empty and generalises the label type. -/
theorem_wanted tokenization_unique {α Label : Type*}
    (rules : List (RegularExpression α × Label)) (w : List α)
    (ts us : List (List α × Label))
    (ht : IsMaximalMunchTokenization rules w ts)
    (hu : IsMaximalMunchTokenization rules w us) : ts = us

end Cslib.Language.Lexing.MaximalMunch
