/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present.v` and `theories/proof/configurations.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present
public import MathlibExt.Combinatorics.FourColor.Configurations
public import MathlibExt.Combinatorics.FourColor.ReducibilityDef
import Mathlib.Tactic.IntervalCases

/-!
# Precomputed data for the presentations

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present.v`), where the quiz tree and the rule forks are precomputed by `vm_compute`.

Here they are given as data, generated mechanically, and proved equal to their definitions:
`theQuizTree = cfquizTree theConfigs` (the quizzes are checked in chunks of 32 configurations)
and `theDruleFork n = druleFork n`. The leaf lists of the quiz tree are also given in buckets
(`theBTree = toB theQuizTree`), which the search `redpartB` scans faster than the leaf lists. The
presentation checks evaluate `theRedpart` and `theDruleFork`, so that the kernel computes the data
only once.

## Main definitions

* `theQuizTree`: the quiz tree of the 633 configurations.
* `theDruleFork`: the rule forks for hub sizes `5, …, 11`.
* `theBTree`: the bucketed quiz tree, `toB theQuizTree`.
* `theRedpart`: `redpartB theBTree`, sound by `no_fit_theRedpart`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.QuizTreeData

/-- Leaf list 0 of the quiz tree. -/
def leaves0 : QuizTree :=
  (.leaf .ask0 .ask0 (.ask1 .qa5) (.leaf .ask0 (.ask1 .qa5) .ask0 (.leaf (.ask1 .qa5) .ask0 .ask0
    .nil)))

/-- Leaf list 1 of the quiz tree. -/
def leaves1 : QuizTree :=
  (.leaf (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.ask1 .qa5) .ask0 .ask0
    .nil))

/-- Leaf list 2 of the quiz tree. -/
def leaves2 : QuizTree :=
  (.leaf .ask0 (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1
    .qa5)) .ask0 .ask0 .nil))

/-- Leaf list 3 of the quiz tree. -/
def leaves3 : QuizTree :=
  (.leaf .ask0 (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa5
    (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))) .ask0 .ask0 .nil)))

/-- Leaf list 4 of the quiz tree. -/
def leaves4 : QuizTree :=
  (.leaf (.ask1 .qa5) .ask0 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.ask1 .qa5)
    .nil))

/-- Leaf list 5 of the quiz tree. -/
def leaves5 : QuizTree :=
  (.leaf .ask0 .ask0 (.askL .qa6 (.askR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))))) (.leaf .ask0
    .ask0 (.askR .qa6 (.askL .qa6 (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))))) (.leaf .ask0 .ask0
    (.askL .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.leaf .ask0 .ask0 (.askR .qa6
    (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) (.leaf .ask0 (.ask1 .qa5) (.askL .qa6
    (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askLL .qa6
    (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))) (.leaf .ask0 .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0
    .ask0 (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askL .qa6 (.askR
    .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))) (.leaf .ask0 .ask0 (.askR .qa6 (.askL .qa6
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))) (.leaf .ask0 .ask0 (.askL .qa6 (.askRR .qa6 (.askL
    .qa5 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))))
    (.leaf .ask0 .ask0 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askR .qa6 (.ask1 .qa6)) .ask0 (.leaf .ask0 .ask0
    (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askLL .qa6 (.askR
    .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) .ask0
    (.leaf (.ask1 .qa5) .ask0 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askR
    .qa6 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) .ask0
    (.leaf (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.ask1 .qa5) (.ask1
    .qa5) .ask0 (.leaf .ask0 .ask0 (.ask1 .qa5) .nil)))))))))))))))))))))))))

/-- Leaf list 6 of the quiz tree. -/
def leaves6 : QuizTree :=
  (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa6
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa6) .ask0 (.leaf (.askR .qa5 (.askL .qa6 (.ask1 .qa6)))
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 .ask0 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))) (.leaf (.askLR .qa6 (.ask1 .qa5) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5)
    .ask0 (.leaf (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.ask1 .qa5)
    .ask0 (.leaf .ask0 (.ask1 .qa5) (.askLL .qa6 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))))) (.leaf (.ask1 .qa5) .ask0 (.askL .qa6 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))))) (.leaf .ask0 (.ask1 .qa5) (.askLL .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf
    (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5)
    .ask0 (.askR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa5 (.ask1 .qa5))
    .ask0 (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askL .qa6 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf
    .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askL .qa6 (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf
    .ask0 .ask0 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1
    .qa6)) (.ask1 .qa5) (.ask1 .qa5) (.leaf (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askLL .qa5 (.askR
    .qa5 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askL .qa5 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))))) (.leaf (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf
    (.askR .qa5 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.ask1
    .qa5) (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa6
    (.ask1 .qa5)) .ask0 (.leaf .ask0 .ask0 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.ask1 .qa5)) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))
    (.leaf .ask0 .ask0 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 .ask0 (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5)))) (.leaf .ask0 (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5
    (.ask1 .qa5)) (.ask1 .qa5) .ask0 (.leaf .ask0 .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1
    .qa5) .ask0 (.ask1 .qa5) .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 7 of the quiz tree. -/
def leaves7 : QuizTree :=
  (.leaf (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))) .ask0 .ask0
    (.leaf (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))) .ask0
    .ask0 (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa6))))
    (.leaf .ask0 .ask0 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) (.leaf
    .ask0 .ask0 (.askL .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.leaf (.askRR
    .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0
    (.leaf (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))))) .ask0
    (.ask1 .qa5) (.leaf .ask0 .ask0 (.askL .qa5 (.askL .qa6 (.askL .qa6 (.askL .qa6 (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5))))))) (.leaf (.ask1 .qa5) .ask0 (.askL .qa6 (.askR .qa6 (.askLL .qa6
    (.askR .qa5 (.ask1 .qa5))))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))) leaves6)))))))))))

/-- Leaf list 8 of the quiz tree. -/
def leaves8 : QuizTree :=
  (.leaf .ask0 (.ask1 .qa5) (.askLL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))
    (.leaf (.askR .qa5 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0
    (.leaf (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0
    (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0
    .ask0 (.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) (.leaf (.askLR .qa6
    (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa6) .ask0 (.leaf .ask0 .ask0 (.askLR .qa6
    (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1
    .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0
    (.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR
    .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askLL .qa6 (.askLR
    .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))) (.leaf (.askR .qa5 (.askRR .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5
    (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askRR .qa5 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askLL
    .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR
    .qa5 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))) (.leaf (.askRR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5
    (.ask1 .qa5)) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askL .qa5 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf
    .ask0 .ask0 (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR
    .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))
    (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf
    .ask0 .ask0 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.ask1
    .qa5) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askL .qa5 (.askL .qa5
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))) (.leaf (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.askL .qa5
    (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askL .qa5
    (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5
    (.ask1 .qa5)) .ask0 (.ask1 .qa5) .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 9 of the quiz tree. -/
def leaves9 : QuizTree :=
  (.leaf (.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))) (.askR
    .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 .ask0 (.askL .qa5 (.askLR .qa6 (.askR .qa6 (.askR .qa6
    (.ask1 .qa6))) (.ask1 .qa5))) (.leaf (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1
    .qa6)))) .ask0 (.ask1 .qa5) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6
    (.askL .qa6 (.ask1 .qa6)))) (.leaf (.askR .qa5 (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askRR
    .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.ask1
    .qa5) (.askR .qa6 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))))) (.leaf (.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1
    .qa5)) (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askLL .qa6
    (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askRR .qa6 (.askLR
    .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 leaves8))))))))))))

/-- Leaf list 10 of the quiz tree. -/
def leaves10 : QuizTree :=
  (.leaf (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 .ask0 (.askR .qa5
    (.ask1 .qa5)) .nil))

/-- Leaf list 11 of the quiz tree. -/
def leaves11 : QuizTree :=
  (.leaf .ask0 .ask0 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)) (.leaf .ask0
    .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.leaf .ask0 .ask0
    (.askR .qa6 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) (.leaf (.askL .qa6 (.ask1
    .qa5)) (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0
    (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))) (.leaf (.askRR
    .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6
    (.ask1 .qa5)) .ask0 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.ask1 .qa5) (.askL
    .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa6) (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5)) .ask0 (.leaf .ask0 .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf
    .ask0 .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askLR
    .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.askLL
    .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa5) .ask0
    (.askRR .qa6 (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) (.leaf .ask0 (.ask1 .qa5)
    (.askR .qa6 (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))) (.leaf (.ask1 .qa5) .ask0
    (.askRR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLL
    .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askRR .qa6 (.askL
    .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa6 (.ask1
    .qa5))) (.leaf .ask0 .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.leaf (.ask1
    .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0
    (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf .ask0
    .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askLL .qa5 (.askR
    .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5)))) (.leaf (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0
    (.leaf (.ask1 .qa5) .ask0 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.ask1
    .qa5)) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR
    .qa6 (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.ask1
    .qa5) (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askRR .qa5
    (.askR .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5)) .ask0
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 12 of the quiz tree. -/
def leaves12 : QuizTree :=
  (.leaf .ask0 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa6 (.ask1 .qa5))) .ask0
    (.leaf .ask0 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa5 (.ask1 .qa5)))
    .ask0 (.leaf .ask0 .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))
    leaves11)))

/-- Leaf list 13 of the quiz tree. -/
def leaves13 : QuizTree :=
  (.leaf .ask0 .ask0 (.askLR .qa5 (.ask1 .qa6) (.askL .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa5
    (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf
    (.askR .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))
    .ask0 (.leaf (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))
    (.leaf (.ask1 .qa5) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa5 (.askL .qa6
    (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa5 (.askRR
    .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL
    .qa5 (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askL .qa6 (.ask1 .qa5)))
    .ask0 (.leaf (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf
    (.ask1 .qa5) .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa6 (.ask1
    .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6
    (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6
    (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5)
    (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6
    (.ask1 .qa5)) (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0
    (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) .ask0
    (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.ask1
    .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askR .qa6 (.ask1
    .qa5))) (.leaf .ask0 .ask0 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf
    .ask0 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 .ask0 (.askLR .qa5 (.ask1 .qa5)
    (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5)
    (.askL .qa5 (.ask1 .qa5)) .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 14 of the quiz tree. -/
def leaves14 : QuizTree :=
  (.leaf .ask0 .ask0 (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))
    (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.askL .qa6
    (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askL .qa6 (.askR .qa6 (.ask1
    .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askR .qa5 (.askR .qa6 (.askL .qa6
    (.ask1 .qa5)))) (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))))
    (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0
    (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0
    (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askL .qa6 (.ask1 .qa5)))
    .ask0 (.leaf (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf
    (.ask1 .qa5) .ask0 (.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askLR .qa5 (.ask1
    .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5))) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))
    (.leaf (.askR .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0
    (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.ask1 .qa5)
    (.askL .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa6
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6
    (.ask1 .qa5)) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0
    (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5)) (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5))
    (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5))
    (.leaf .ask0 .ask0 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf .ask0 .ask0
    (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askR .qa5 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)
    leaves13))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 15 of the quiz tree. -/
def leaves15 : QuizTree :=
  (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6
    (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL
    .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa6
    (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.askL .qa6
    (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))))
    (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.ask1
    .qa5) .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1
    .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))
    (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0
    (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1
    .qa5)) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa6
    (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askR .qa6 (.ask1
    .qa5)) (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))) (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askR .qa6
    (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1
    .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5
    (.ask1 .qa5)))) .ask0 (.leaf (.askRR .qa6 (.askLR .qa5 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa6)))
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa6
    (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa6 (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5)))) (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5))
    (.askLR .qa6 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6
    (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf
    (.askR .qa5 (.ask1 .qa5)) .ask0 (.askRR .qa5 (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))) (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askL .qa5 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))))) (.leaf (.askR .qa5 (.ask1 .qa5)) .ask0 (.askRR .qa6 (.askLR .qa5 (.askR
    .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) (.askLL .qa6 (.askLR
    .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askLL .qa6 (.askR .qa6
    (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askLR .qa6 (.askLL .qa6
    (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa6 (.ask1 .qa5)
    (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askLL .qa5 (.askR
    .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa6
    (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLL
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 .ask0 (.askLR .qa5 (.askL .qa5 (.ask1
    .qa5)) (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askLL .qa5 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) leaves14))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 16 of the quiz tree. -/
def leaves16 : QuizTree :=
  (.leaf .ask0 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5)
    .ask0 (.askR .qa7 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.leaf .ask0 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))
    (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf
    (.ask1 .qa5) .ask0 (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf .ask0 (.ask1
    .qa5) (.askLR .qa7 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5))
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askR
    .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0 (.leaf .ask0 (.askL .qa6 (.ask1 .qa5))
    (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0
    (.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa6
    (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askL
    .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6 (.ask1
    .qa5)) (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.ask1 .qa5))
    .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1
    .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLL .qa6
    (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa5
    (.askL .qa6 (.ask1 .qa5)) (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.ask1
    .qa5)) .ask0 (.askRR .qa5 (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.leaf .ask0
    (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))
    (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5)))) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa6 (.askL .qa6
    (.ask1 .qa5)))) (.leaf .ask0 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))) (.leaf .ask0 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askL .qa5
    (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askR .qa5 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5
    (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa6 (.askL
    .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))
    (.ask1 .qa5) (.leaf .ask0 .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askRR .qa6 (.askL .qa6 (.ask1
    .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.leaf (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6)) (.askL .qa6 (.ask1 .qa5)) .ask0
    (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa6))) .ask0
    (.leaf (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0
    (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5))
    leaves15))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 17 of the quiz tree. -/
def leaves17 : QuizTree :=
  (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf
    (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf
    .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.leaf
    (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) (.leaf
    (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.leaf
    .ask0 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.askRR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.leaf
    .ask0 (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.leaf
    .ask0 .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))))
    (.leaf (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf
    .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa7
    (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa7 (.askL .qa5
    (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa7 (.askR .qa5
    (.ask1 .qa5)))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) .ask0
    (.leaf (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askLR
    .qa7 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askL .qa6
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa5 (.ask1 .qa6) (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5))) (.leaf (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5)
    (.leaf .ask0 .ask0 (.askLR .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf
    .ask0 .ask0 (.askLR .qa7 (.ask1 .qa5) (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0
    .ask0 (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0
    (.askLR .qa7 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR
    .qa7 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa7
    (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLR
    .qa7 (.ask1 .qa5) (.ask1 .qa6)) .ask0 (.leaf (.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5)) (.askL
    .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 .ask0 (.askR .qa5 (.askL .qa7 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5)
    (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) .ask0
    (.leaf (.askRR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0
    (.leaf (.ask1 .qa5) .ask0 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa7 (.askL .qa5
    (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 leaves16))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 18 of the quiz tree. -/
def leaves18 : QuizTree :=
  (.leaf .ask0 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.leaf
    (.ask1 .qa5) .ask0 (.askR .qa7 (.askL .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) (.leaf
    .ask0 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) (.leaf
    (.ask1 .qa5) .ask0 (.askR .qa7 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.leaf
    .ask0 .ask0 (.askLR .qa7 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5))
    (.leaf .ask0 .ask0 (.askLR .qa7 (.ask1 .qa5) (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5)))) (.leaf .ask0 (.ask1 .qa5) (.askL .qa7 (.askLR .qa7 (.ask1 .qa5) (.askR .qa5 (.ask1
    .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa7 (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.ask1
    .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLL .qa7 (.askR .qa5 (.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5)))) .ask0 (.leaf (.askRR .qa7 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5)
    (.askR .qa5 (.ask1 .qa5))))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5))
    .ask0 (.askR .qa5 (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.leaf .ask0 (.askL .qa6
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.ask1 .qa5)) (.askL .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0
    (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askL
    .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa7
    (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL
    .qa7 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5))
    .ask0 (.askR .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askL .qa7 (.askR .qa6
    (.ask1 .qa5))) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa7 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askL .qa7 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askLR .qa7 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa7
    (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askLR
    .qa6 (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5)) (.leaf .ask0 .ask0
    (.askLR .qa6 (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) (.leaf .ask0
    .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.leaf
    (.ask1 .qa5) (.askL .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0
    .ask0 (.askLR .qa5 (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.leaf
    (.ask1 .qa6) (.askLR .qa7 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0
    .ask0 (.askLR .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))) (.leaf
    .ask0 .ask0 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))
    (.leaf .ask0 (.ask1 .qa5) (.askLR .qa6 (.askLL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))
    (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa7 (.askL .qa5
    (.askL .qa5 (.ask1 .qa5))))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa7 (.askLR .qa5 (.askLL .qa5
    (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))) (.leaf .ask0 (.ask1 .qa5) (.askL .qa7 (.askLR .qa5
    (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5))))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLL
    .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askRR .qa7 (.askLR
    .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR
    .qa5 (.ask1 .qa5)) .ask0 (.askRR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))
    (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) (.askLL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6
    (.ask1 .qa5)))) leaves17)))))))))))))))))))))))))))))))))))))))

/-- Leaf list 19 of the quiz tree. -/
def leaves19 : QuizTree :=
  (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5)
    (.ask1 .qa5) (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5) (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))
    (.leaf (.ask1 .qa5) .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.leaf (.ask1
    .qa5) (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askLR
    .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))
    .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askL .qa5 (.askR .qa6 (.askR .qa5
    (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa6 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5))
    (.leaf .ask0 (.ask1 .qa5) (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askL .qa5 (.ask1
    .qa5)) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1
    .qa5)) (.ask1 .qa5) (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5))
    (.leaf (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0
    (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1
    .qa5)) .ask0 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5))
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.ask1 .qa5) (.leaf .ask0 (.ask1 .qa5)
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5
    (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1
    .qa5) .ask0 (.askLR .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf (.askR
    .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askRR
    .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5
    (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5)
    (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))
    (.leaf .ask0 .ask0 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf (.askR .qa5
    (.ask1 .qa5)) (.ask1 .qa5) (.ask1 .qa5) (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askL .qa5
    (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5))
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 20 of the quiz tree. -/
def leaves20 : QuizTree :=
  (.leaf (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5)
    (.askL .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL
    .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1
    .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6
    (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0
    (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5
    (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)) (.leaf
    (.ask1 .qa5) .ask0 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa6)) (.leaf (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa6)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa5
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6))) (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0
    (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)))
    (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0
    (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1
    .qa5)) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 .ask0 (.askLR .qa5 (.askL
    .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa6
    (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf
    .ask0 .ask0 (.askL .qa5 (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1
    .qa5)))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))) (.leaf (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)) (.leaf (.askRR .qa5 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa5 (.ask1
    .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa5 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1
    .qa5)) (.leaf (.askRR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5))
    .ask0 (.leaf (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5))
    .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf
    .ask0 .ask0 (.askLR .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf (.askR
    .qa5 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.ask1 .qa5) (.leaf .ask0 .ask0 (.askLR .qa5
    (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askL .qa5
    (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5
    (.ask1 .qa5)) (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0
    (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))
    leaves19))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 21 of the quiz tree. -/
def leaves21 : QuizTree :=
  (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa6))
    (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))))
    (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1
    .qa5))) (.leaf (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6)) (.ask1 .qa6) (.ask1 .qa5)
    (.leaf .ask0 .ask0 (.askLR .qa5 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa6))) (.ask1
    .qa6)) (.leaf (.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.ask1 .qa5)
    (.leaf .ask0 .ask0 (.askLR .qa5 (.askL .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1
    .qa5)) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))
    (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf
    (.ask1 .qa5) .ask0 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) (.leaf
    (.askR .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf
    (.ask1 .qa5) .ask0 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) (.leaf
    (.askR .qa5 (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6))) (.askL .qa5 (.ask1 .qa5))
    .ask0 (.leaf (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa6 (.askR .qa5
    (.ask1 .qa5))) (.leaf (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askLR .qa6 (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askL .qa5
    (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askL .qa5 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0
    (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askL .qa5 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))))) (.leaf (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.askR
    .qa5 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askL .qa5 (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))))) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askL .qa6 (.askL .qa5
    (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))) (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1
    .qa5))))) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5))) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))
    (.leaf .ask0 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    (.leaf (.askR .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))
    (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0
    (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askLR
    .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf (.askR .qa6 (.askL .qa6 (.ask1
    .qa5))) (.ask1 .qa5) (.ask1 .qa5) (.leaf .ask0 .ask0 (.askLR .qa5 (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))) (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1
    .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.askR
    .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) leaves20))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 22 of the quiz tree. -/
def leaves22 : QuizTree :=
  (.leaf .ask0 .ask0 (.askLR .qa5 (.askL .qa7 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)))
    (.leaf (.askR .qa7 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf
    (.askL .qa6 (.ask1 .qa5)) (.askL .qa7 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1
    .qa5) .ask0 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa7 (.ask1 .qa5))) (.leaf (.ask1
    .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa6)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5)
    .ask0 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5))) (.leaf (.askLR .qa7
    (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 .ask0
    (.askLR .qa7 (.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5)) (.leaf (.ask1
    .qa5) (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5)
    .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askL
    .qa7 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5
    (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa6
    (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 .ask0 (.askLR
    .qa5 (.askL .qa5 (.ask1 .qa5)) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5)
    .ask0 (.askLR .qa5 (.ask1 .qa6) (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa6)
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5)
    (.askL .qa5 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.leaf .ask0 .ask0 (.askLR
    .qa5 (.askL .qa5 (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askR .qa7
    (.askL .qa5 (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1
    .qa5)) .ask0 (.askR .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa5 (.ask1
    .qa5)) .ask0 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askL .qa7
    (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) .ask0
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askLR
    .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) .ask0 (.askLR
    .qa5 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askR .qa7
    (.askL .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askL .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) .ask0
    (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 .ask0 (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.askL .qa5
    (.ask1 .qa5))) (.leaf (.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))))) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)) (.askLL .qa5 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5))) (.leaf (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5)) (.askLL .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))
    (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6))
    (.ask1 .qa5))) (.leaf (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6))) .ask0 (.askR .qa5
    (.askL .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa6) (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askR
    .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa6) (.askL .qa5
    (.askR .qa6 (.ask1 .qa5))) leaves21))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 23 of the quiz tree. -/
def leaves23 : QuizTree :=
  (.leaf (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askLR .qa8 (.askR .qa5 (.ask1 .qa5)) (.ask1
    .qa5)) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa7 (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5)) (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa6))) (.leaf (.ask1 .qa5) (.askLR .qa7
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))) (.leaf (.askR .qa5 (.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5))) (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa7 (.askR .qa6 (.ask1 .qa5)))
    (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5))
    (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5
    (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.leaf (.askR .qa5 (.askR .qa7 (.askL .qa5
    (.ask1 .qa5)))) .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5 (.ask1
    .qa5)) (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askL
    .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf
    (.askR .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5))))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))
    (.leaf (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa6 (.ask1 .qa5))
    (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))))
    (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))))
    (.leaf (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5))
    (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))
    leaves22)))))))))))))))))))

/-- Leaf list 24 of the quiz tree. -/
def leaves24 : QuizTree :=
  (.leaf (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 .ask0
    (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))) .nil)))

/-- Leaf list 25 of the quiz tree. -/
def leaves25 : QuizTree :=
  (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))
    (.ask1 .qa6))) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa6))) (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askLL .qa6 (.askLR .qa5
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))) .ask0 (.leaf (.ask1 .qa5) (.askLR .qa6 (.askLL .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6
    (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa5)
    (.askLL .qa6 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf
    (.ask1 .qa5) .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1
    .qa5)))) (.leaf (.ask1 .qa5) (.askLL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))
    .ask0 (.leaf (.ask1 .qa5) .ask0 (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5)))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))))
    .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf
    .ask0 .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))) (.leaf (.ask1
    .qa6) (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf .ask0 .ask0 (.askLR
    .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0
    .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.ask1 .qa5))
    (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askLL .qa6 (.askLR
    .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askRR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL
    .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLL
    .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askRR .qa5
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.leaf (.ask1
    .qa5) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 .ask0 (.askR .qa6 (.askLR .qa5
    (.ask1 .qa5) (.ask1 .qa5))) (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1
    .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.ask1 .qa5)
    .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) .ask0 (.askRR .qa5 (.askR .qa5
    (.askR .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0
    .nil))))))))))))))))))))))))))))))))))))

/-- Leaf list 26 of the quiz tree. -/
def leaves26 : QuizTree :=
  (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5))))) (.leaf
    .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf
    .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.leaf
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1
    .qa5) .ask0 (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0
    (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1
    .qa5) (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askL
    .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1
    .qa5)) (.leaf (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.ask1
    .qa5))) .ask0 (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1
    .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5
    (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL
    .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askLL .qa5 (.askR
    .qa5 (.ask1 .qa5))) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5))
    (.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5))
    (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR
    .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1 .qa5)
    (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf
    .ask0 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5)
    .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5))
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))
    (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0
    (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL
    .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5))
    (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5))
    (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5))
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 27 of the quiz tree. -/
def leaves27 : QuizTree :=
  (.leaf (.askLR .qa8 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5)))) (.leaf .ask0 .ask0 (.askLR .qa7 (.askR .qa6 (.ask1 .qa6)) (.askLR
    .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))) (.leaf (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)) (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa6))) .ask0 (.leaf (.askR .qa5
    (.ask1 .qa5)) .ask0 (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.leaf
    (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0
    (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1
    .qa5) .ask0 (.askR .qa6 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))) (.leaf (.askR
    .qa5 (.ask1 .qa5)) .ask0 (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.ask1 .qa5)) (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf .ask0
    .ask0 (.askLR .qa7 (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) (.leaf
    .ask0 (.ask1 .qa5) (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))) (.leaf
    .ask0 .ask0 (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))) (.leaf (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa5 (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))) (.ask1 .qa6))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askRR .qa5 (.askLR
    .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6)))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)
    (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askL .qa5 (.ask1
    .qa5)) (.ask1 .qa6) (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa6
    (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 .ask0
    (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.ask1
    .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askL .qa5
    (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.ask1 .qa5) (.askLR
    .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5 (.ask1
    .qa5)) (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.ask1 .qa5) (.askR
    .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) (.leaf (.askR .qa5 (.ask1 .qa5))
    (.askL .qa5 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa6)))) .ask0 (.leaf (.ask1 .qa5)
    (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))
    leaves26))))))))))))))))))))))))))))

/-- Leaf list 28 of the quiz tree. -/
def leaves28 : QuizTree :=
  (.leaf (.ask1 .qa5) (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askLR .qa5 (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa6))) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa6
    (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1
    .qa5)) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))
    (.leaf .ask0 .ask0 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) (.leaf
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf
    .ask0 (.ask1 .qa5) (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))) (.leaf
    (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0
    (.ask1 .qa5) (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0
    .ask0 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))) (.leaf (.askR .qa6
    (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) (.askL .qa5
    (.askL .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa5
    (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf
    (.askR .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5
    (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .nil)))))))))))))))))))

/-- Leaf list 29 of the quiz tree. -/
def leaves29 : QuizTree :=
  (.leaf .ask0 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 (.ask1 .qa5) .ask0
    .nil))

/-- Leaf list 30 of the quiz tree. -/
def leaves30 : QuizTree :=
  (.leaf (.askL .qa6 (.askR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf
    (.askR .qa6 (.askL .qa6 (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.askL
    .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.askR .qa6 (.askL
    .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.askL .qa6 (.askRR .qa6
    (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa6 (.askLL .qa6 (.askR .qa6
    (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))
    .ask0 .ask0 (.leaf (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf
    (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askL .qa6 (.askR .qa6
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.askR .qa6 (.askL .qa6 (.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.askL .qa6 (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0
    .ask0 (.leaf (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askR .qa6 (.askL .qa6
    (.ask1 .qa5))) .ask0 .ask0 (.leaf .ask0 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa6)) (.leaf (.askL
    .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 .ask0 (.leaf .ask0 (.ask1 .qa5) (.askLL
    .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1
    .qa5) (.leaf (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1
    .qa5) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))) (.leaf .ask0 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 (.ask1
    .qa5) (.ask1 .qa5) (.leaf (.ask1 .qa5) .ask0 .ask0 .nil)))))))))))))))))))))))))

/-- Leaf list 31 of the quiz tree. -/
def leaves31 : QuizTree :=
  (.leaf (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)) .ask0 .ask0 (.leaf
    (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.askR .qa6
    (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf .ask0 (.askL .qa6
    (.ask1 .qa5)) (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askR
    .qa6 (.askL .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))) .ask0 (.ask1 .qa5) (.leaf .ask0
    (.askRR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.ask1 .qa6) (.askLR .qa6 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 .ask0
    (.leaf (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf .ask0 (.ask1
    .qa5) (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf .ask0 (.ask1
    .qa5) (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askRR .qa6
    (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) (.ask1 .qa5) .ask0 (.leaf (.askR .qa6
    (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))) .ask0 (.ask1 .qa5) (.leaf (.askRR .qa5
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askL .qa6 (.ask1
    .qa5)) (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askL
    .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0 .ask0
    (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1
    .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa6 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))) .ask0 .ask0 (.leaf (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 .ask0
    (.leaf (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.askL .qa5
    (.ask1 .qa5)) (.leaf (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0
    (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)) .ask0 .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6
    (.ask1 .qa5)) (.ask1 .qa5) .ask0 (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) .ask0 .ask0
    (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askRR .qa5 (.askR
    .qa5 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 32 of the quiz tree. -/
def leaves32 : QuizTree :=
  (.leaf .ask0 .ask0 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa6 (.ask1 .qa5)))
    (.leaf .ask0 .ask0 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa5 (.ask1
    .qa5))) (.leaf (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0 .ask0
    leaves31)))

/-- Leaf list 33 of the quiz tree. -/
def leaves33 : QuizTree :=
  (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1
    .qa5))) (.ask1 .qa6))) (.leaf (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5))
    .ask0 (.ask1 .qa5) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askLL .qa6 (.askLR .qa5
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))) (.leaf .ask0 (.ask1 .qa5) (.askLR .qa6 (.askLL .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5)) (.leaf .ask0 (.askL .qa6
    (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.ask1 .qa5)
    (.askLL .qa6 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askRR
    .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0
    (.leaf .ask0 (.ask1 .qa5) (.askLL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))
    (.leaf (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0
    (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))))
    (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf .ask0 (.ask1 .qa6)
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf (.askLR .qa6 (.ask1 .qa5) (.askR
    .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askR .qa6
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))) (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5))
    (.ask1 .qa5) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askLL .qa6 (.askLR
    .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))) (.leaf (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL
    .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askLL
    .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askRR .qa5 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.askL .qa6
    (.ask1 .qa5)))) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5)
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1
    .qa5))) .ask0 .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) .ask0 .ask0
    (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)
    (.askL .qa5 (.ask1 .qa5)) (.leaf (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.ask1
    .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    .nil))))))))))))))))))))))))))))))))))))

/-- Leaf list 34 of the quiz tree. -/
def leaves34 : QuizTree :=
  (.leaf .ask0 (.askL .qa6 (.askR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0 (.leaf .ask0
    (.askR .qa6 (.askL .qa6 (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))))) .ask0 (.leaf .ask0 (.askL
    .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) .ask0 (.leaf .ask0 (.askR .qa6 (.askL
    .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0 (.leaf (.ask1 .qa5) (.askL .qa6 (.askRR
    .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1
    .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0
    (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askL .qa6
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askL .qa6 (.askR .qa6 (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))))) .ask0 (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5))))) .ask0 (.leaf .ask0 (.askL .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))
    .ask0 (.leaf .ask0 (.askR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0
    (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa6)) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askL .qa6
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))
    .ask0 (.ask1 .qa5) (.leaf (.ask1 .qa5) .ask0 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf
    .ask0 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askR .qa6 (.ask1 .qa5))
    .ask0 (.ask1 .qa5) (.leaf (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf
    (.ask1 .qa5) .ask0 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) .ask0 (.ask1
    .qa5) (.leaf .ask0 (.ask1 .qa5) .ask0 .nil)))))))))))))))))))))))))

/-- Leaf list 35 of the quiz tree. -/
def leaves35 : QuizTree :=
  (.leaf .ask0 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.leaf (.ask1 .qa5) (.askR .qa6
    (.askR .qa6 (.ask1 .qa6))) .ask0 (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) .ask0 (.ask1
    .qa5) (.leaf .ask0 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5)
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    .ask0 (.ask1 .qa5) (.leaf .ask0 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.ask1 .qa5) (.leaf
    .ask0 (.ask1 .qa5) (.ask1 .qa5) (.leaf (.ask1 .qa5) (.ask1 .qa5) .ask0 (.leaf (.ask1 .qa5)
    .ask0 (.ask1 .qa5) .nil))))))))))))

/-- Leaf list 36 of the quiz tree. -/
def leaves36 : QuizTree :=
  (.leaf (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.ask1 .qa5) .ask0
    (.leaf .ask0 (.ask1 .qa5) (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))
    (.leaf (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.askL .qa6
    (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL
    .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6
    (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askL .qa6 (.ask1
    .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf
    .ask0 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL
    .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf
    (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1
    .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))) (.leaf (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5) (.leaf .ask0 (.ask1 .qa5) (.askLL .qa5 (.askL .qa6 (.askR .qa5 (.ask1
    .qa5)))) (.leaf (.askRR .qa5 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf
    (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa5
    (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) .ask0
    (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.askR .qa6
    (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askL .qa6 (.ask1
    .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))
    (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1
    .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))
    .ask0 (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa5
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL
    .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.ask1 .qa5) (.askLL .qa5 (.askL
    .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1
    .qa5) (.askL .qa5 (.ask1 .qa5)) .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 37 of the quiz tree. -/
def leaves37 : QuizTree :=
  (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf
    .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf
    (.askR .qa5 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    .ask0 (.leaf .ask0 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.askLL .qa6 (.askR .qa5
    (.ask1 .qa5)))) (.leaf (.askLR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.askRR .qa6 (.askL
    .qa5 (.ask1 .qa5)))) .ask0 .ask0 (.leaf .ask0 .ask0 (.askLR .qa6 (.askLL .qa6 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa5 (.askL .qa6 (.ask1
    .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5)))) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0
    (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askL .qa6 (.ask1
    .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa6
    (.askR .qa6 (.ask1 .qa6))) .ask0 (.leaf .ask0 (.askL .qa6 (.askL .qa6 (.ask1 .qa6))) (.askL
    .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5)
    .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf
    (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    .ask0 (.leaf .ask0 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.leaf (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askLR .qa6 (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 leaves36))))))))))))))))))))))))

/-- Leaf list 38 of the quiz tree. -/
def leaves38 : QuizTree :=
  (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))
    (.leaf (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))) (.ask1 .qa5) .ask0
    (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))))
    (.leaf (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) .ask0
    (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))
    (.leaf (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0
    (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    (.leaf (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0
    (.leaf .ask0 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    (.leaf (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0
    (.ask1 .qa5) (.askL .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.askR .qa5 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa5
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askL .qa6
    (.ask1 .qa5)))) (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0
    (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1
    .qa5)) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5
    (.ask1 .qa5))) (.leaf (.askR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5) .ask0
    (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.askLR
    .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5)
    (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf (.askR .qa5 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5)
    .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) (.leaf
    (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1
    .qa5) (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) (.askL
    .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6
    (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))) (.leaf (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf
    .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.ask1
    .qa5) (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))) .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 39 of the quiz tree. -/
def leaves39 : QuizTree :=
  (.leaf (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))) (.ask1
    .qa5) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5))))) (.leaf (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askL .qa6
    (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.askR .qa6
    (.ask1 .qa5)))) (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa5
    (.ask1 .qa5))) (.leaf (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.askR .qa6 (.ask1
    .qa6))) .ask0 (.leaf .ask0 (.askL .qa6 (.askL .qa6 (.ask1 .qa6))) (.askL .qa5 (.askL .qa5
    (.ask1 .qa5))) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0
    (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0
    (.ask1 .qa5) (.askL .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.ask1 .qa5) .ask0
    leaves38)))))))))))))

/-- Leaf list 40 of the quiz tree. -/
def leaves40 : QuizTree :=
  (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.ask1 .qa5)
    .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa6) .ask0 (.askLR
    .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5
    (.askL .qa6 (.ask1 .qa6))) (.leaf .ask0 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))
    .ask0 (.leaf (.ask1 .qa5) .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa6 (.askL .qa5 (.ask1
    .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5))) (.leaf (.ask1 .qa5) (.askLL .qa6 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))))
    .ask0 (.leaf .ask0 (.askL .qa6 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))) (.ask1
    .qa5) (.leaf (.ask1 .qa5) (.askLL .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR
    .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askRR .qa6 (.askL
    .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askL .qa6 (.askL .qa5 (.askL .qa6
    (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf
    (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askL .qa6 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5))) .ask0 (.leaf .ask0 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf
    .ask0 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa6)) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))
    (.ask1 .qa5) (.leaf .ask0 (.askL .qa5 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))))
    .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf
    (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5)
    (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR
    .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.ask1
    .qa5) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) .ask0
    (.leaf .ask0 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa5
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) .ask0
    (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))
    .ask0 (.leaf (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.ask1 .qa5)
    .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0
    (.ask1 .qa5) (.ask1 .qa5) .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 41 of the quiz tree. -/
def leaves41 : QuizTree :=
  (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa6))))
    (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1
    .qa6)))) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))) .ask0
    (.leaf .ask0 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0 (.leaf
    .ask0 (.askL .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) .ask0 (.leaf (.askR .qa6
    (.ask1 .qa5)) .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.leaf
    .ask0 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5)))))) (.leaf .ask0 (.askL .qa5 (.askL .qa6 (.askL .qa6 (.askL .qa6 (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5))))))) .ask0 (.leaf .ask0 (.askL .qa6 (.askR .qa6 (.askLL .qa6 (.askR .qa5
    (.ask1 .qa5))))) (.ask1 .qa5) (.leaf (.askLL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0
    (.askR .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1
    .qa5))) .ask0 leaves40)))))))))))

/-- Leaf list 42 of the quiz tree. -/
def leaves42 : QuizTree :=
  (.leaf (.ask1 .qa5) .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))
    (.leaf (.ask1 .qa5) (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) .ask0
    (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6 (.ask1
    .qa5)) .ask0 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL
    .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askRR .qa5
    (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askL .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5))
    (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.ask1
    .qa5) .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa6
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL
    .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa6
    (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))
    (.ask1 .qa5) (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))) (.leaf (.ask1 .qa5) (.askLL .qa5 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf
    (.ask1 .qa5) .ask0 (.askRR .qa5 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5)
    .ask0 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa5 (.askR .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1
    .qa5) (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5))
    (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6
    (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5
    (.ask1 .qa5)) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf
    (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa5
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa5 (.askLL .qa5 (.askR
    .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0
    (.leaf (.ask1 .qa5) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa5 (.ask1
    .qa5)) .ask0 .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 43 of the quiz tree. -/
def leaves43 : QuizTree :=
  (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.askRR .qa6 (.askL .qa5 (.ask1
    .qa5)))) (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.askLL .qa6 (.askR .qa5
    (.ask1 .qa5)))) .ask0 (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))
    (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askLR .qa6 (.askLL .qa6 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) .ask0 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR
    .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5)))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR
    .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.ask1
    .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.askR .qa6 (.ask1
    .qa6))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa6))) (.askL
    .qa5 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLR .qa6 (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askRR .qa6 (.askLR
    .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) leaves42))))))))))))))))))))))))

/-- Leaf list 44 of the quiz tree. -/
def leaves44 : QuizTree :=
  (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askLR .qa6 (.askR .qa6 (.ask1 .qa5))
    (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))
    (.leaf .ask0 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR
    .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))) (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLR .qa6 (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.askR .qa6
    (.ask1 .qa5))) (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL
    .qa5 (.askL .qa6 (.ask1 .qa5))) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askLL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf (.askRR .qa5
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5
    (.ask1 .qa5)) (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL
    .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5))
    (.ask1 .qa5) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa5 (.ask1
    .qa5)) (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.askL .qa5 (.ask1
    .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askL .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0
    (.leaf (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa5 (.askR .qa6
    (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askR .qa6
    (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.ask1
    .qa5) .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5 (.ask1 .qa5))
    (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) .ask0
    (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.ask1
    .qa5)) (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa5
    (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLL
    .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL
    .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) .ask0
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 45 of the quiz tree. -/
def leaves45 : QuizTree :=
  (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf
    (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0
    (.askL .qa6 (.ask1 .qa5)) (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf .ask0
    (.ask1 .qa5) (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL
    .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5
    (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6
    (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa6
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5)
    .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) (.leaf .ask0 (.askR .qa6
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0
    (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))
    (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1
    .qa5)) (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLR .qa6
    (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5)
    (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR
    .qa5 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6
    (.ask1 .qa5)) .ask0 (.askR .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa5
    (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa5
    (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR
    .qa6 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5)
    (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.ask1
    .qa5) (.askR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa5 (.ask1 .qa5))
    .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa5)) (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6 (.askL .qa5
    (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askL .qa6
    (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0
    (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR
    .qa5 (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0
    (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askL .qa6 (.askR .qa5 (.ask1
    .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa5
    (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5))
    .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.leaf
    .ask0 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5)
    (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    leaves44))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 46 of the quiz tree. -/
def leaves46 : QuizTree :=
  (.leaf (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askL .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa5
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa5
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askL
    .qa5 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa5
    (.ask1 .qa5)) .ask0 (.askR .qa7 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf (.askR .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa7 (.askL .qa5
    (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa7 (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa7 (.askL .qa5 (.askL .qa5
    (.ask1 .qa5)))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) .ask0
    (.leaf (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL
    .qa6 (.askL .qa6 (.ask1 .qa6))) (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa6))) (.askR .qa5 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))
    .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6
    (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) (.leaf (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))) (.askLL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askRR
    .qa6 (.askLR .qa5 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa6))) (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))) .ask0 (.leaf .ask0 .ask0 (.askLR .qa6 (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa6) (.leaf (.askL .qa6 (.ask1
    .qa5)) .ask0 (.askLR .qa6 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL
    .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf
    (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf
    .ask0 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf
    (.askR .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf
    .ask0 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf
    (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf
    (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf
    .ask0 (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf
    .ask0 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf
    (.ask1 .qa5) (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf (.askR
    .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0
    (.askR .qa6 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))
    leaves45))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 47 of the quiz tree. -/
def leaves47 : QuizTree :=
  (.leaf .ask0 (.ask1 .qa5) (.askLR .qa7 (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)) (.ask1 .qa5))) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa7 (.askLR .qa5 (.ask1
    .qa5) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa6))) (.leaf (.askLR .qa6
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))
    .ask0 (.leaf (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.askLR .qa6 (.ask1 .qa5)
    (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa7
    (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))))) .ask0 (.leaf (.askR .qa6 (.askR .qa7
    (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa7 (.askR .qa5
    (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL
    .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.askR .qa7
    (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa5 (.ask1 .qa5) (.askL .qa7
    (.askR .qa6 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR
    .qa6 (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))) (.leaf .ask0 (.askL
    .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5)))) (.leaf .ask0 (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.askL
    .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa7
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa7 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa7
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))) (.leaf .ask0 (.askL .qa7 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa6 (.askR .qa7 (.askL .qa5 (.ask1
    .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))
    (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askR .qa7 (.askL .qa5 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa7 (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5))) .ask0 (.leaf (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askL
    .qa5 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL .qa7 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))
    (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf
    (.askR .qa6 (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) .ask0
    leaves46))))))))))))))))))))))))))))))))))))))

/-- Leaf list 48 of the quiz tree. -/
def leaves48 : QuizTree :=
  (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1
    .qa5)))) (.leaf (.askLR .qa5 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa6)) .ask0 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))) (.leaf (.askL .qa5 (.askR .qa5 (.ask1 .qa5))) .ask0 (.askLR .qa6 (.askL
    .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askL .qa6
    (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1
    .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) .ask0
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL .qa6 (.askR
    .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)))) (.leaf (.askR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) .ask0
    (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askL
    .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa5
    (.ask1 .qa5))) .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.askL .qa5
    (.ask1 .qa5)))) (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) .ask0 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)) (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.leaf (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.leaf .ask0 (.askL .qa6 (.ask1 .qa5)) (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))
    (.leaf .ask0 (.ask1 .qa5) (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)))
    (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.leaf
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf
    .ask0 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))
    (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa5 (.ask1
    .qa5))) (.leaf (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6
    (.ask1 .qa5)) .ask0 (.leaf (.askR .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa5
    (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.leaf (.askR .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))) (.leaf (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1
    .qa5)) .ask0 (.leaf (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa5 (.ask1
    .qa5)) .ask0 (.leaf (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.askR .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))
    (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5
    (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askLR
    .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.leaf (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5
    (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5
    (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 49 of the quiz tree. -/
def leaves49 : QuizTree :=
  (.leaf .ask0 (.ask1 .qa5) (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)))) (.leaf (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa6
    (.ask1 .qa5)) .ask0 leaves48))

/-- Leaf list 50 of the quiz tree. -/
def leaves50 : QuizTree :=
  (.leaf (.ask1 .qa5) (.askLL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) .ask0
    (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))))
    (.leaf (.ask1 .qa5) .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))))
    (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0
    (.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) .ask0 (.leaf (.ask1 .qa6)
    .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askLR .qa6 (.askL
    .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askL
    .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askLL .qa5 (.askR
    .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) .ask0 (.askRR .qa6 (.askLR
    .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askLL .qa6 (.askLR .qa5
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR
    .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa6 (.ask1
    .qa5) (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askRR
    .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa5 (.askLL .qa5
    (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askR
    .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))
    .ask0 (.leaf (.ask1 .qa5) .ask0 (.askRR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.leaf
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa6
    (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0
    (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa6 (.askL
    .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askL
    .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.ask1 .qa5) (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askL .qa5 (.askL .qa5 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))))) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.leaf (.ask1 .qa5) (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf
    .ask0 (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa5) .ask0
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)
    (.leaf .ask0 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askR .qa5
    (.ask1 .qa5)) .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 51 of the quiz tree. -/
def leaves51 : QuizTree :=
  (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa6 (.askL
    .qa5 (.ask1 .qa5))))) (.leaf .ask0 (.askL .qa5 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa6))) (.ask1 .qa5))) .ask0 (.leaf .ask0 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.askL .qa6
    (.askL .qa6 (.ask1 .qa6)))) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6
    (.ask1 .qa6)))) (.ask1 .qa5) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askRR .qa6
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askLR .qa6
    (.ask1 .qa5) (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))) (.leaf (.askR
    .qa6 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) (.ask1
    .qa5) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5))))) (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa6
    (.askL .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa6
    (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askLL .qa6 (.askLR .qa5 (.askL
    .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askRR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) leaves50))))))))))))

/-- Leaf list 52 of the quiz tree. -/
def leaves52 : QuizTree :=
  (.leaf (.ask1 .qa5) (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) .ask0
    (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))
    (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) .ask0
    (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))
    (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0
    (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))
    (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0
    (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))
    (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0
    (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.ask1
    .qa5) (.askL .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf (.ask1 .qa5) .ask0
    (.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa5 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0
    (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6 (.ask1
    .qa5)) .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL
    .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR
    .qa5 (.ask1 .qa5))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))
    .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.leaf
    (.ask1 .qa5) (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf (.ask1 .qa5)
    .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askLR .qa5
    (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa5 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)))
    (.leaf (.ask1 .qa5) (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf (.ask1
    .qa5) .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askLR
    .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) .ask0
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5
    (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askL .qa6
    (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.ask1 .qa5) (.askLL .qa5
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 53 of the quiz tree. -/
def leaves53 : QuizTree :=
  (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1
    .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa5 (.askL
    .qa6 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.askR .qa6
    (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.askR
    .qa5 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa5
    (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) .ask0 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa6))) (.askL .qa5 (.askL .qa5
    (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf
    (.ask1 .qa5) .ask0 (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.leaf
    (.ask1 .qa5) (.askL .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) .ask0 (.leaf
    (.ask1 .qa5) .ask0 (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))
    leaves52)))))))))))))

/-- Leaf list 54 of the quiz tree. -/
def leaves54 : QuizTree :=
  (.leaf (.ask1 .qa5) .ask0 (.askR .qa7 (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1
    .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))
    (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1
    .qa5)))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))) .ask0 (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.askL .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.askRR .qa6
    (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.askLL .qa5 (.askL
    .qa5 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL
    .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5
    (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askLR .qa5
    (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5
    (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askL .qa6
    (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))))
    .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0
    .nil))))))))))))))))

/-- Leaf list 55 of the quiz tree. -/
def leaves55 : QuizTree :=
  (.leaf (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.ask1
    .qa5)) .ask0 .nil))

/-- Leaf list 56 of the quiz tree. -/
def leaves56 : QuizTree :=
  (.leaf (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askR
    .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa6 (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa6) (.leaf .ask0 (.askR .qa5 (.askL .qa6 (.ask1
    .qa6))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))
    .ask0 .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))
    (.ask1 .qa5) (.leaf .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))
    (.ask1 .qa5) (.leaf (.askLL .qa6 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) .ask0
    (.ask1 .qa5) (.leaf (.askL .qa6 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))) (.ask1
    .qa5) .ask0 (.leaf (.askLL .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5)
    (.leaf .ask0 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR
    .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askRR .qa6 (.askL
    .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa6
    (.ask1 .qa5)))) .ask0 .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)
    (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5))) .ask0 .ask0 (.leaf (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 .ask0
    (.leaf (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5)) .ask0 .ask0 (.leaf (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa6)) (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))
    (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))))
    .ask0 .ask0 (.leaf (.ask1 .qa5) (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0
    (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askLL
    .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5))
    (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf
    .ask0 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.ask1
    .qa5) (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 .ask0 (.leaf .ask0 (.askR .qa5
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5))
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5)))) .ask0 .ask0 (.leaf (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf
    .ask0 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 .ask0
    (.leaf (.ask1 .qa5) (.ask1 .qa5) .ask0 .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 57 of the quiz tree. -/
def leaves57 : QuizTree :=
  (.leaf .ask0 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))) .ask0
    (.leaf .ask0 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa6))))
    .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))) .ask0 .ask0
    (.leaf (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf
    (.askL .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf .ask0
    (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))
    (.leaf (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5)))))) .ask0 (.leaf (.askL .qa5 (.askL .qa6 (.askL .qa6 (.askL .qa6 (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5))))))) .ask0 .ask0 (.leaf (.askL .qa6 (.askR .qa6 (.askLL .qa6 (.askR .qa5
    (.ask1 .qa5))))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLL .qa6 (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR
    .qa6 (.ask1 .qa5)) leaves56)))))))))))

/-- Leaf list 58 of the quiz tree. -/
def leaves58 : QuizTree :=
  (.leaf (.askLR .qa5 (.ask1 .qa6) (.askL .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf .ask0 (.askLR .qa5
    (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0
    (.askR .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))
    (.leaf (.askR .qa6 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5
    (.ask1 .qa5)) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.askL .qa6
    (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa5 (.askRR .qa6 (.askL .qa5 (.ask1
    .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askLL .qa6 (.askR .qa5
    (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askL .qa6 (.ask1 .qa5)))
    (.leaf .ask0 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0
    (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) .ask0
    .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1
    .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1
    .qa5)) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.ask1 .qa5) (.leaf (.askR .qa6
    (.ask1 .qa5)) (.ask1 .qa5) (.ask1 .qa5) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1
    .qa5)) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL
    .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))
    (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1
    .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0
    (.ask1 .qa5) (.leaf (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) .ask0 .ask0 (.leaf
    (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)) .ask0 .ask0 (.leaf (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1
    .qa5)) (.ask1 .qa5) (.leaf (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa5
    (.ask1 .qa5)) (.leaf (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0
    (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa5 (.ask1 .qa5) (.ask1
    .qa5)) .ask0 .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5
    (.ask1 .qa5)) .ask0 (.ask1 .qa5) .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 59 of the quiz tree. -/
def leaves59 : QuizTree :=
  (.leaf (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) .ask0
    .ask0 (.leaf (.askRR .qa5 (.askL .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)
    (.leaf (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askLL
    .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5
    (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6 (.askL .qa6
    (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askL .qa6
    (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1
    .qa5) .ask0 (.leaf (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5)
    (.leaf (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL
    .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa6 (.askL .qa6
    (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL .qa6
    (.askR .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))) .ask0 .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askL .qa6 (.ask1
    .qa5))) (.leaf .ask0 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5
    (.ask1 .qa5)) .ask0 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6
    (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askL .qa6 (.ask1
    .qa5)) (.leaf (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf
    (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa6 (.askL .qa6
    (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa6
    (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0
    .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf .ask0
    (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0
    (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0
    (.leaf (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 .ask0 (.leaf (.askLR .qa6
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askR .qa5 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    leaves58))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 60 of the quiz tree. -/
def leaves60 : QuizTree :=
  (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa6 (.askR
    .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0
    (.ask1 .qa5) (.leaf (.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0
    (.leaf (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR
    .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askLR .qa6 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))
    (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askL .qa6
    (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5))
    (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6 (.askL .qa6 (.ask1 .qa5))
    (.askL .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.askR
    .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.ask1 .qa5)) .ask0 .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1
    .qa5)))) .ask0 .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.ask1 .qa5))))
    .ask0 .ask0 (.leaf (.askLR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0
    .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5
    (.ask1 .qa5)))) (.leaf .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa6)))
    (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa6
    (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6 (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5)))) (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5))
    (.askLR .qa6 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6
    (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askRR
    .qa5 (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa5 (.ask1 .qa5)) .ask0
    (.leaf (.askLL .qa5 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0 (.askL .qa5
    (.ask1 .qa5)) (.leaf (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askR
    .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))) .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.askLL
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))
    (.ask1 .qa5)) .ask0 (.ask1 .qa5) (.leaf (.askLR .qa6 (.ask1 .qa5) (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))
    (.askR .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))
    (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askRR
    .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askLL .qa5
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) leaves59))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 61 of the quiz tree. -/
def leaves61 : QuizTree :=
  (.leaf (.askL .qa7 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa7
    (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askR .qa5 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askLR
    .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))
    .ask0 (.ask1 .qa5) (.leaf (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5)
    .ask0 (.leaf (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1 .qa5) .ask0 (.leaf
    (.askLR .qa7 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR
    .qa5 (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))))) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5))
    (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) (.leaf (.askL .qa6 (.askR .qa6
    (.askL .qa6 (.ask1 .qa5)))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askL .qa6
    (.askR .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6 (.askL .qa6
    (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askLR .qa6 (.askL
    .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askL .qa6
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)) .ask0 .ask0 (.leaf (.askLR .qa6 (.ask1
    .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))) .ask0 .ask0 (.leaf (.askL .qa5 (.ask1 .qa5))
    (.askR .qa6 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa5 (.askL
    .qa6 (.ask1 .qa5)) (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askRR
    .qa5 (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa6 (.ask1 .qa5)) .ask0
    (.leaf (.askLL .qa5 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0 (.askL .qa6
    (.ask1 .qa5)) (.leaf (.askRR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5) (.leaf (.askLL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askL
    .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askL .qa6 (.askR
    .qa6 (.ask1 .qa5))) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askL .qa6 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5)))) (.leaf (.askR .qa5 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.ask1
    .qa5) .ask0 (.leaf (.askLR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1
    .qa5))) .ask0 .ask0 (.leaf (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa6 (.askL .qa6
    (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5)))) (.leaf (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5) (.leaf (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6)) (.askL .qa6
    (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.ask1 .qa6) (.askL .qa5
    (.ask1 .qa6))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0
    (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))
    leaves60))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 62 of the quiz tree. -/
def leaves62 : QuizTree :=
  (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.leaf
    .ask0 (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf
    (.askL .qa6 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) .ask0 (.ask1 .qa5) (.leaf
    (.askR .qa6 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) (.ask1 .qa5) .ask0 (.leaf
    (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf
    (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) (.leaf
    (.askRR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf
    (.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) .ask0 .ask0
    (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.leaf
    (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf
    .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa7
    (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR
    .qa7 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askL .qa7 (.askR
    .qa5 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.ask1
    .qa5) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) (.leaf
    .ask0 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6
    (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5))
    .ask0 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askL .qa6 (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa6 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))
    (.ask1 .qa5) .ask0 (.leaf (.askLR .qa5 (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))
    .ask0 .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.leaf
    (.askLR .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 .ask0 (.leaf (.askLR
    .qa7 (.ask1 .qa5) (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askLR .qa7
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askLR .qa7 (.askR
    .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askLR .qa7 (.askR .qa5
    (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askLR .qa7 (.askL .qa6 (.ask1
    .qa5)) (.askL .qa5 (.ask1 .qa5))) .ask0 .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLR
    .qa7 (.ask1 .qa5) (.ask1 .qa6)) (.leaf .ask0 (.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5)) (.askL
    .qa5 (.ask1 .qa5)) (.leaf (.askR .qa5 (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))))
    .ask0 .ask0 (.leaf (.ask1 .qa5) .ask0 (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))
    (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))
    (.leaf .ask0 (.askRR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5))
    (.leaf (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa7
    (.askL .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5))
    leaves61))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 63 of the quiz tree. -/
def leaves63 : QuizTree :=
  (.leaf (.askL .qa7 (.askR .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) .ask0 (.ask1 .qa5) (.leaf
    (.askR .qa7 (.askL .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) (.ask1 .qa5) .ask0 (.leaf
    (.askL .qa7 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) .ask0 (.ask1 .qa5) (.leaf
    (.askR .qa7 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.ask1 .qa5) .ask0 (.leaf
    (.askLR .qa7 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5)) .ask0 .ask0
    (.leaf (.askLR .qa7 (.ask1 .qa5) (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))) .ask0
    .ask0 (.leaf (.askL .qa7 (.askLR .qa7 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))) .ask0 (.ask1
    .qa5) (.leaf (.askR .qa7 (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))) (.ask1 .qa5)
    .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLL .qa7 (.askR .qa5 (.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5)))) (.leaf .ask0 (.askRR .qa7 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5)
    (.askR .qa5 (.ask1 .qa5))))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.askR .qa6 (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5))))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askR
    .qa6 (.ask1 .qa5))) .ask0 (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0
    (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askL
    .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa6
    (.ask1 .qa5)) (.askR .qa7 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa6 (.ask1
    .qa5)) (.ask1 .qa5) (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.askR .qa7
    (.askL .qa6 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))) .ask0 (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5))
    (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5))
    .ask0 (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.leaf (.askLR .qa7 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askLR .qa7 (.askL
    .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askLR .qa6
    (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5)) .ask0 .ask0 (.leaf (.askLR
    .qa6 (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) .ask0 .ask0
    (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askL .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf
    (.askLR .qa5 (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) .ask0 .ask0
    (.leaf (.ask1 .qa5) (.ask1 .qa6) (.askLR .qa7 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf
    (.askLR .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))) .ask0 .ask0
    (.leaf (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) .ask0
    .ask0 (.leaf (.askLR .qa6 (.askLL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5))
    .ask0 (.ask1 .qa5) (.leaf (.askLR .qa6 (.ask1 .qa5) (.askRR .qa7 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))))) (.ask1 .qa5) .ask0 (.leaf (.askR .qa7 (.askLR .qa5 (.askLL .qa5 (.askR .qa6 (.ask1
    .qa5))) (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askRR
    .qa5 (.askL .qa6 (.ask1 .qa5))))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5))
    (.askLL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askRR .qa7
    (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askRR
    .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) .ask0
    (.leaf (.askLL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) .ask0 (.askL .qa5
    (.ask1 .qa5)) leaves62)))))))))))))))))))))))))))))))))))))))

/-- Leaf list 64 of the quiz tree. -/
def leaves64 : QuizTree :=
  (.leaf (.askR .qa6 (.askR .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5))))) (.ask1 .qa5) .ask0 (.leaf
    (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf
    (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf
    (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askR
    .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askR .qa6 (.askR .qa6
    (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askR .qa5
    (.askL .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0
    (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0
    (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.ask1 .qa5))
    .ask0 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))
    .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa6
    (.ask1 .qa5))) (.leaf (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))) .ask0
    .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))) .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)) .ask0 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5
    (.ask1 .qa5)) (.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6
    (.ask1 .qa5)) (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.askR
    .qa5 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askR
    .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))
    .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askL .qa6
    (.ask1 .qa5))) (.leaf (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.ask1 .qa5) (.leaf
    (.askLR .qa6 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askLR .qa6
    (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1
    .qa5)) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))
    (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))
    (.ask1 .qa5) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))
    .ask0 .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR
    .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 65 of the quiz tree. -/
def leaves65 : QuizTree :=
  (.leaf .ask0 (.askLR .qa8 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))) (.leaf (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))))
    (.ask1 .qa5) .ask0 (.leaf (.askLR .qa7 (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))) .ask0 .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)) (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa6))) (.leaf (.askR .qa7 (.askLR
    .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR
    .qa7 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6
    (.ask1 .qa5)) .ask0 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa6
    (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askR .qa7
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR
    .qa6 (.ask1 .qa5)) (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf (.askLR .qa7
    (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.askLR
    .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askLR
    .qa7 (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))) .ask0 .ask0 (.leaf .ask0 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa5 (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))
    (.ask1 .qa6))) (.leaf (.askRR .qa5 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6)))) (.askR
    .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askR .qa6 (.askL .qa6 (.askR
    .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa6) (.leaf (.askR .qa6 (.askR .qa5
    (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6 (.askL .qa6
    (.ask1 .qa5)) (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askL .qa6 (.ask1
    .qa5)) (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) .ask0 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askLR .qa6 (.askL .qa6 (.ask1
    .qa5)) (.askR .qa6 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askL .qa6 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5)))) .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askL .qa6 (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL
    .qa5 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa6)))) (.leaf (.askR .qa6 (.askL .qa5
    (.ask1 .qa5))) (.ask1 .qa5) (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askLR .qa6 (.askL
    .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))
    leaves64))))))))))))))))))))))))))))

/-- Leaf list 66 of the quiz tree. -/
def leaves66 : QuizTree :=
  (.leaf .ask0 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)) .ask0 (.leaf .ask0
    (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) .ask0 (.leaf .ask0 (.askR .qa6
    (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0 (.leaf (.askLL .qa6 (.askLR .qa5
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5)
    (.askR .qa6 (.askL .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))) .ask0 (.leaf (.askL .qa5
    (.ask1 .qa5)) .ask0 (.askRR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0
    (.ask1 .qa6) (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf
    .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askLR .qa6 (.askLL
    .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.ask1 .qa5) (.leaf (.askLL .qa6 (.askLR
    .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askRR .qa6
    (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) (.ask1 .qa5) (.leaf (.ask1 .qa5) (.askR
    .qa6 (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))) .ask0 (.leaf .ask0 (.askRR .qa5
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askLL .qa5 (.askL .qa6 (.ask1
    .qa5))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6 (.askRR .qa6 (.askL
    .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa6 (.ask1
    .qa5))) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.ask1
    .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))) .ask0 (.leaf .ask0 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf
    .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))
    .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))
    (.leaf .ask0 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa5 (.ask1
    .qa5)) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))
    .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askL
    .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askL .qa5 (.ask1
    .qa5)) .ask0 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askRR .qa5 (.askR .qa5
    (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.ask1 .qa5)
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 67 of the quiz tree. -/
def leaves67 : QuizTree :=
  (.leaf (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa6 (.ask1 .qa5))) .ask0 .ask0
    (.leaf (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa5 (.ask1 .qa5))) .ask0
    .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0
    leaves66)))

/-- Leaf list 68 of the quiz tree. -/
def leaves68 : QuizTree :=
  (.leaf .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.ask1 .qa5)
    (.leaf (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL
    .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askL
    .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))
    .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL
    .qa6 (.ask1 .qa5)) (.leaf (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1
    .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa6 (.askR .qa6 (.askR .qa5
    (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1
    .qa5) (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6
    (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6
    (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))
    (.ask1 .qa5) (.leaf (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)) (.leaf (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))
    (.leaf (.askLL .qa5 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0
    (.askRR .qa5 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askR .qa5
    (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0
    (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL
    .qa6 (.askR .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5))) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf
    .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5))
    .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1
    .qa5) (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa5
    (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6
    (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL
    .qa5 (.ask1 .qa5)) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))
    .ask0 (.ask1 .qa5) (.leaf (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf
    .ask0 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.ask1
    .qa5) .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 69 of the quiz tree. -/
def leaves69 : QuizTree :=
  (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf
    .ask0 (.askR .qa5 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))) (.leaf (.askL .qa5 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askLR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.askRR
    .qa6 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1
    .qa5))) (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 .ask0 (.leaf .ask0 (.askR .qa5 (.askL
    .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6 (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0
    (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5))
    (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askR
    .qa6 (.askR .qa6 (.ask1 .qa6))) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askL .qa6 (.askL .qa6
    (.ask1 .qa6))) (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5)
    (.leaf (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0
    (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.leaf (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))
    (.askR .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1
    .qa5)) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) leaves68))))))))))))))))))))))))

/-- Leaf list 70 of the quiz tree. -/
def leaves70 : QuizTree :=
  (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL
    .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))
    .ask0 (.ask1 .qa5) (.leaf (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5)
    .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf
    .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0
    (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5))
    (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6
    (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))
    (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))
    (.leaf .ask0 (.askRR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5))
    (.leaf (.askRR .qa5 (.askL .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf
    (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askRR
    .qa6 (.askL .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askLL .qa6
    (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1
    .qa5)) .ask0 (.askR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askL .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askR
    .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1
    .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf
    .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6
    (.ask1 .qa5)) (.ask1 .qa5) (.ask1 .qa5) (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0
    (.ask1 .qa5) (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askL
    .qa6 (.ask1 .qa5)) .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5))
    (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))
    (.leaf (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0
    (.askR .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askRR .qa5
    (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5))
    (.askL .qa5 (.ask1 .qa5)) .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 71 of the quiz tree. -/
def leaves71 : QuizTree :=
  (.leaf (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askLR
    .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLR
    .qa6 (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa6
    (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6
    (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askL
    .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa6 (.ask1
    .qa5)) .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askR .qa6 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))) (.askR .qa5
    (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL
    .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLR
    .qa6 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.ask1
    .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa6
    (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5
    (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa6 (.ask1
    .qa5) (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askL .qa6
    (.ask1 .qa5))) (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)) .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askL .qa6 (.askL .qa5
    (.ask1 .qa5)))) (.ask1 .qa5) (.ask1 .qa5) (.leaf (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askL .qa5
    (.ask1 .qa5))) (.leaf (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0
    (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6
    (.ask1 .qa5)) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.askL .qa6
    (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1
    .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askL .qa6 (.askR .qa5
    (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))
    (.leaf .ask0 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR
    .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa6 (.ask1
    .qa5)) .ask0 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))) (.ask1 .qa5) (.ask1 .qa5) leaves70))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 72 of the quiz tree. -/
def leaves72 : QuizTree :=
  (.leaf .ask0 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0
    (.askR .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0
    (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL
    .qa7 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa7
    (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.leaf .ask0 (.askR
    .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa7 (.askL .qa5
    (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.ask1
    .qa5) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))
    (.leaf .ask0 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa6))) (.askL .qa5 (.ask1
    .qa5)) (.leaf (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa5 (.ask1 .qa5)))
    .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR
    .qa5 (.ask1 .qa5))))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))) (.askLL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0
    (.askRR .qa6 (.askLR .qa5 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa6))) (.askL .qa6 (.askL .qa5
    (.ask1 .qa5))) (.leaf (.askLR .qa6 (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askRR
    .qa6 (.askL .qa5 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.ask1 .qa6) (.askR .qa6 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5)))) (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askLR .qa6 (.askR .qa5
    (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6
    (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0
    (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR
    .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa6
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))) .ask0 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR
    .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6
    (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR
    .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) .ask0 (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)) .ask0 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askL .qa6
    (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.ask1 .qa5) (.leaf (.askR .qa6 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))) .ask0 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa6 (.ask1 .qa5) (.askR
    .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5))
    leaves71))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 73 of the quiz tree. -/
def leaves73 : QuizTree :=
  (.leaf (.askLR .qa7 (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)) (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askLR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa6))) (.ask1 .qa5) .ask0 (.leaf .ask0
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1
    .qa5)))) (.leaf .ask0 (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.askLR .qa6 (.ask1
    .qa5) (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa7
    (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))))) (.leaf .ask0 (.askR .qa6 (.askR .qa7
    (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askLR
    .qa6 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))) .ask0 (.leaf (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.askR
    .qa7 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.askR .qa7
    (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.askL .qa7
    (.askR .qa6 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa7 (.askLR
    .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa6 (.ask1
    .qa5)) .ask0 (.askL .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.askR .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))) (.ask1 .qa5) .ask0
    (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))) (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.askL
    .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askR .qa7
    (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa7 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa7 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))
    (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askL .qa7 (.askR .qa5
    (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa7
    (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))
    (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa7
    (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))
    (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa7 (.askR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa7 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa7 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5))) (.leaf .ask0 (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))
    (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1
    .qa5) (.ask1 .qa5) (.leaf (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5)
    (.ask1 .qa5) (.leaf (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.askL .qa6
    (.ask1 .qa5)) (.leaf (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1
    .qa5)) .ask0 (.leaf (.askL .qa7 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.ask1
    .qa5) (.leaf (.askR .qa7 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))
    leaves72))))))))))))))))))))))))))))))))))))))

/-- Leaf list 74 of the quiz tree. -/
def leaves74 : QuizTree :=
  (.leaf (.askR .qa7 (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))) (.ask1
    .qa5) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5)) (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5
    (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5
    (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5
    (.askL .qa6 (.ask1 .qa5))) (.leaf (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1
    .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.askR .qa5
    (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5
    (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5))
    (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5))
    (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5))
    (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.askL .qa6
    (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5))
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5
    (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askLL .qa5
    (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5
    (.ask1 .qa5))) .nil))))))))))))))))

/-- Leaf list 75 of the quiz tree. -/
def leaves75 : QuizTree :=
  (.leaf .ask0 (.askLR .qa5 (.ask1 .qa6) (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)) (.leaf
    (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.askR .qa6 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.leaf (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))
    (.leaf (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf
    (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL
    .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa5
    (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5))
    .ask0 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1
    .qa5)) .ask0 (.leaf (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5))
    (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL
    .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))
    .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.ask1 .qa5) (.leaf (.askR .qa5 (.ask1
    .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5
    (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5
    (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.ask1
    .qa5) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))) (.ask1 .qa5) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf
    (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1
    .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))
    .ask0 (.leaf .ask0 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)) .ask0 (.leaf (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1
    .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.ask1
    .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))
    .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.ask1 .qa5) (.askL .qa5
    (.ask1 .qa5)) .ask0 .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 76 of the quiz tree. -/
def leaves76 : QuizTree :=
  (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))))
    .ask0 (.leaf (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))
    (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    (.ask1 .qa5) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL
    .qa6 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa6
    (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5))
    .ask0 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))) (.ask1 .qa5) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))))
    .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf
    (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6
    (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa6 (.askR .qa6 (.ask1
    .qa5))) (.ask1 .qa5) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6
    (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5)))
    (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askLR .qa5
    (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) (.ask1 .qa5) (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))
    (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askR .qa6 (.ask1
    .qa5))) .ask0 (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))
    (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.ask1
    .qa5) (.askL .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.askL
    .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askR
    .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf
    (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))
    .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL
    .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa6
    (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf
    .ask0 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askLR .qa6
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa5 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) .ask0
    leaves75))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 77 of the quiz tree. -/
def leaves77 : QuizTree :=
  (.leaf (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6
    (.ask1 .qa5)) .ask0 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6
    (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.askL .qa6
    (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5)
    (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0
    (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa6
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1
    .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))
    .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.askL .qa6
    (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa6 (.askR .qa6 (.ask1
    .qa5)) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa6 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askR .qa6
    (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askLR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1
    .qa5)) .ask0 (.leaf (.askLL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)))) .ask0
    (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askRR .qa6 (.askLR .qa5
    (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa6))) (.leaf (.askL .qa6 (.askLL .qa6 (.askR .qa5 (.ask1
    .qa5)))) .ask0 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askLR .qa5 (.ask1 .qa5) (.ask1
    .qa5)) .ask0 (.askR .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askLR .qa6 (.askLL
    .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL
    .qa5 (.ask1 .qa5)) .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5))))
    (.leaf .ask0 (.askRR .qa5 (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa5
    (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askL .qa5 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))))) .ask0 (.leaf .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askLL .qa6 (.askLR .qa5
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askLL .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.ask1 .qa5) (.askLR .qa6 (.askLL .qa6 (.askR
    .qa5 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa6
    (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa6 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa6 (.askL .qa6 (.ask1
    .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askLL .qa6 (.askR .qa6 (.ask1
    .qa5))) (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.askL .qa5 (.ask1
    .qa5)) (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askLL .qa5 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.ask1 .qa5) leaves76))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 78 of the quiz tree. -/
def leaves78 : QuizTree :=
  (.leaf (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR
    .qa7 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.askL
    .qa5 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))) .ask0 (.leaf .ask0 (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5)
    (.leaf .ask0 (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.ask1
    .qa5) (.askLR .qa7 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6
    (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.leaf (.askL .qa6 (.askR .qa6 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5))
    (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.askL .qa6
    (.askR .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.askL .qa6
    (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa6 (.askL
    .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa6 (.ask1
    .qa5)) (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1
    .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))) .ask0 (.leaf (.askLL .qa6 (.askR .qa6 (.ask1
    .qa5))) (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.askL
    .qa6 (.ask1 .qa5)) (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askRR
    .qa5 (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa6 (.ask1 .qa5)) (.leaf
    (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))
    .ask0 (.leaf (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6
    (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askL
    .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askR .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askL .qa5 (.ask1
    .qa5)) .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))))
    (.ask1 .qa5) (.leaf .ask0 (.askLR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5
    (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa6 (.askL
    .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1
    .qa5) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))))) .ask0 (.leaf (.ask1 .qa5) (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))) (.askR .qa6
    (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1
    .qa5) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1
    .qa6)) (.leaf (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa6))) .ask0 (.askR .qa6 (.ask1
    .qa5)) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf
    (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0
    leaves77))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 79 of the quiz tree. -/
def leaves79 : QuizTree :=
  (.leaf (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf
    (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) .ask0 (.leaf
    .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) (.ask1 .qa5) (.leaf
    .ask0 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf
    .ask0 (.askRR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf
    (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf
    .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) .ask0
    (.leaf (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.ask1 .qa5) (.leaf
    (.askL .qa6 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf
    .ask0 (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf
    (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.ask1 .qa5)) .ask0 (.askR .qa7 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6 (.ask1
    .qa5)) (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))
    (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5)))) .ask0 (.leaf (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5))
    (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0
    (.askR .qa6 (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.askL .qa6 (.askLR
    .qa7 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa6 (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5))) .ask0 (.leaf (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5) (.ask1 .qa6)
    (.leaf .ask0 (.askLR .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf
    .ask0 (.askLR .qa7 (.ask1 .qa5) (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0
    (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR
    .qa7 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa7
    (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa7 (.askL
    .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa6)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askLR .qa7
    (.ask1 .qa6) (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askL .qa7 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5)
    .ask0 (.leaf (.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1
    .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askRR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5))) (.leaf .ask0 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.ask1 .qa5)) .ask0 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))
    leaves78))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 80 of the quiz tree. -/
def leaves80 : QuizTree :=
  (.leaf (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) .ask0 (.leaf
    .ask0 (.askR .qa7 (.askL .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) (.ask1 .qa5) (.leaf
    (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) .ask0 (.leaf
    .ask0 (.askR .qa7 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.ask1 .qa5) (.leaf
    .ask0 (.askLR .qa7 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5)) .ask0
    (.leaf .ask0 (.askLR .qa7 (.ask1 .qa5) (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))))
    .ask0 (.leaf (.ask1 .qa5) (.askL .qa7 (.askLR .qa7 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))))
    .ask0 (.leaf .ask0 (.askR .qa7 (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))) (.ask1
    .qa5) (.leaf (.askLL .qa7 (.askR .qa5 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))))
    .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askRR .qa7 (.askL .qa5
    (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))))) (.leaf .ask0 (.askR .qa5 (.askR .qa6
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askR
    .qa7 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL
    .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6
    (.ask1 .qa5)) (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR
    .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5)) (.askR .qa7 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askL .qa7 (.askR .qa6
    (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.askR .qa7
    (.askL .qa6 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa7 (.askR .qa6 (.ask1
    .qa5))) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5))
    (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askL .qa7 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askLR .qa7 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa7 (.askL .qa5
    (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askLR .qa6 (.askL
    .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askLR .qa6
    (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) .ask0 (.leaf .ask0 (.askLR
    .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) .ask0 (.leaf (.askL .qa7
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa5
    (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askLR .qa7
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1 .qa5) (.ask1 .qa6) (.leaf .ask0 (.askLR .qa6
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR
    .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.ask1
    .qa5) (.askLR .qa6 (.askLL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5)) .ask0
    (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))))
    (.ask1 .qa5) (.leaf .ask0 (.askR .qa7 (.askLR .qa5 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5)))
    (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.ask1 .qa5) (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askRR
    .qa5 (.askL .qa6 (.ask1 .qa5))))) .ask0 (.leaf (.askLL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR
    .qa6 (.ask1 .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0
    (.askRR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.leaf .ask0 (.askRR .qa7
    (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL
    .qa5 (.ask1 .qa5)) (.askLL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) .ask0
    leaves79)))))))))))))))))))))))))))))))))))))))

/-- Leaf list 81 of the quiz tree. -/
def leaves81 : QuizTree :=
  (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5))
    .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))
    (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5)
    (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL
    .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1
    .qa5)) .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) .ask0 (.leaf (.askLR .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5))
    .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa5 (.ask1
    .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askLR .qa6 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5))
    .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5)
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL
    .qa5 (.askL .qa6 (.ask1 .qa5))) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    (.askLL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.askRR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.leaf
    (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL
    .qa5 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.ask1 .qa5)
    (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1
    .qa5)) (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askR .qa5 (.askL .qa5
    (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.askL .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5
    (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))
    (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL
    .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askR .qa6
    (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0
    (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa5 (.ask1
    .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6
    (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.ask1
    .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askLL .qa5 (.askL
    .qa5 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0
    (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5
    (.ask1 .qa5)) .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 82 of the quiz tree. -/
def leaves82 : QuizTree :=
  (.leaf (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL
    .qa6 (.ask1 .qa5)) (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf (.ask1
    .qa5) (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL
    .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa5
    (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6
    (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR
    .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) (.ask1 .qa5) (.leaf (.askR .qa6
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR
    .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askRR .qa6 (.askL
    .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askLL .qa6
    (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa6 (.askLL .qa5 (.askR
    .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1
    .qa5)) .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askR
    .qa5 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0
    (.askR .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL
    .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa5
    (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6
    (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askR .qa6 (.askR
    .qa5 (.ask1 .qa5))) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.askR
    .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa6 (.ask1
    .qa5) (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5))
    (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askR .qa6 (.askL .qa5 (.ask1
    .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1
    .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1
    .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf
    (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6
    (.ask1 .qa5)) .ask0 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6 (.askR .qa6
    (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL
    .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1
    .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf
    .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa5
    (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) leaves81))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 83 of the quiz tree. -/
def leaves83 : QuizTree :=
  (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askL .qa5
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.ask1 .qa5)) .ask0 (.askR .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa5
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa5
    (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR
    .qa7 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.ask1 .qa5)) .ask0 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.askL .qa7
    (.askR .qa5 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5))
    .ask0 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))
    (.ask1 .qa5) (.leaf (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5))
    (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askL
    .qa5 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1
    .qa6))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6)))
    (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL
    .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa6
    (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) .ask0 (.leaf (.askLL .qa6 (.askLR .qa5
    (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa5 (.ask1
    .qa5)) (.ask1 .qa6))) (.leaf .ask0 (.askLR .qa6 (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askLL .qa6 (.askR .qa5 (.ask1
    .qa5))) (.ask1 .qa6) (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askLR
    .qa6 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5))
    (.leaf (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5))
    (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))
    (.leaf .ask0 (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5))
    (.leaf (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0
    (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5))
    (.leaf (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0
    (.leaf (.askL .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa6 (.ask1 .qa5))
    (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))
    (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5))
    (.leaf (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0
    (.leaf (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0
    (.leaf (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf
    .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf
    (.askR .qa6 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) .ask0
    leaves82))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 84 of the quiz tree. -/
def leaves84 : QuizTree :=
  (.leaf (.ask1 .qa5) (.askLR .qa7 (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)) (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa6))) (.ask1 .qa5) (.leaf (.askL .qa6
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1
    .qa5)) (.leaf (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.askL .qa7 (.askR .qa5 (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5)))))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0
    (.askR .qa6 (.askR .qa7 (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))) (.leaf .ask0
    (.askLR .qa6 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))) (.leaf (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askLR .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))
    (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askLR
    .qa5 (.ask1 .qa5) (.askL .qa7 (.askR .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6 (.askR .qa7
    (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))) (.ask1 .qa5) (.leaf (.askL .qa7 (.askLR
    .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0
    (.askR .qa6 (.askR .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))) (.ask1 .qa5)
    (.leaf (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.askL .qa6 (.ask1
    .qa5)) .ask0 (.leaf (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1
    .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa7 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa7
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askR .qa6 (.askR .qa7 (.askL .qa5 (.askL
    .qa5 (.ask1 .qa5))))) (.ask1 .qa5) (.leaf (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))
    (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))
    .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa7
    (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa7
    (.askL .qa5 (.ask1 .qa5))) (.leaf (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) .ask0
    (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa7 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) .ask0
    (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa7 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5)))) (.ask1 .qa5) (.leaf (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))
    (.ask1 .qa5) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))) .ask0 (.leaf .ask0 (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6
    (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa7 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.ask1
    .qa5) (.leaf (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5)
    (.leaf (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5))
    leaves83))))))))))))))))))))))))))))))))))))))

/-- Leaf list 85 of the quiz tree. -/
def leaves85 : QuizTree :=
  (.leaf (.askLR .qa6 (.ask1 .qa5) (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) .ask0
    (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa6 (.askLR .qa5
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.askLR .qa5
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLR
    .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa6 (.ask1
    .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askLR .qa5 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askLR .qa5 (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5))) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))) .ask0 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askLR
    .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0
    (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askLR .qa5 (.askR .qa6 (.ask1 .qa5))
    (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askLR .qa5 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0
    (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa5 (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0
    (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askR
    .qa5 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5
    (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askL .qa5
    (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5
    (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR
    .qa6 (.ask1 .qa5)) (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa6
    (.ask1 .qa5)) (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askLR .qa5
    (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6
    (.ask1 .qa5)) .ask0 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf .ask0 (.askLR
    .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa5
    (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR
    .qa5 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa5 (.askL .qa6 (.ask1
    .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5
    (.askL .qa6 (.ask1 .qa5))) (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5
    (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))
    (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0
    (.askR .qa5 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1
    .qa5)) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa5
    (.ask1 .qa5)) (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) .ask0
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 86 of the quiz tree. -/
def leaves86 : QuizTree :=
  (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5))) .ask0 (.leaf (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))
    .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa5 (.askLR
    .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa5 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR
    .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.leaf
    (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))
    .ask0 (.leaf (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.askR .qa5 (.askL .qa6 (.askL .qa5
    (.ask1 .qa5)))) (.leaf (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa5
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.askL
    .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5))
    (.askLR .qa6 (.ask1 .qa5) (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.leaf (.askR
    .qa6 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))) .ask0 leaves85))))))))))))))

/-- Leaf list 87 of the quiz tree. -/
def leaves87 : QuizTree :=
  (.leaf (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf
    .ask0 (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa5
    (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .nil))))

/-- Leaf list 88 of the quiz tree. -/
def leaves88 : QuizTree :=
  (.leaf (.ask1 .qa5) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.ask1 .qa5)
    (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)
    (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.ask1
    .qa5) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa5
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 (.askL .qa5 (.ask1 .qa5))
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa6 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1
    .qa5) (.leaf (.ask1 .qa5) (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askL .qa5
    (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa5 (.askL
    .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5) (.askR .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))) .ask0 (.leaf .ask0 (.askLR .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5))
    .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf
    (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa5
    (.askL .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL
    .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))
    (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))
    .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL
    .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1
    .qa5)) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.ask1
    .qa5) (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askLR
    .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa5
    (.ask1 .qa5)) .ask0 (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa5
    (.ask1 .qa5)) .ask0 (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa5
    (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5)
    (.leaf .ask0 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5)
    (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 89 of the quiz tree. -/
def leaves89 : QuizTree :=
  (.leaf (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5)
    (.askL .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1
    .qa5)) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa6
    (.ask1 .qa5))) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))
    (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR
    .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa5 (.askL
    .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa5
    (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR
    .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))
    (.leaf .ask0 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa6)) (.ask1 .qa5) (.leaf (.askR
    .qa6 (.ask1 .qa6)) (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa5 (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa6))) (.ask1 .qa5) (.leaf .ask0 (.askL .qa5 (.ask1 .qa5)) (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))
    (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5) (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.leaf .ask0 (.askLR
    .qa5 (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5))) .ask0
    (.leaf .ask0 (.ask1 .qa5) (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5)))) (.leaf .ask0 (.askL .qa5 (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))
    (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5)) (.askRR
    .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askLR .qa5 (.askLL .qa5 (.askR .qa6 (.ask1
    .qa5))) (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askRR .qa5 (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askRR
    .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1
    .qa5)))) .ask0 (.leaf .ask0 (.askLR .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5))
    .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0
    (.askLR .qa5 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa5
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5))) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))
    leaves88))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 90 of the quiz tree. -/
def leaves90 : QuizTree :=
  (.leaf .ask0 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa6)) (.askL .qa6 (.ask1 .qa5))
    (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0
    (.leaf .ask0 (.askLR .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)))
    .ask0 (.leaf (.ask1 .qa6) (.ask1 .qa5) (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6))
    (.leaf .ask0 (.askLR .qa5 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa6))) (.ask1 .qa6))
    .ask0 (.leaf (.ask1 .qa5) (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))
    (.leaf .ask0 (.askLR .qa5 (.askL .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5))
    .ask0 (.leaf (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))
    (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    .ask0 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5)) (.leaf
    .ask0 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) (.ask1 .qa5) (.leaf
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1
    .qa6))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5))) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))
    (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa5 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))))) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.askR .qa6 (.askL .qa6
    (.ask1 .qa5)))) (.leaf (.ask1 .qa5) (.askL .qa5 (.askL .qa5 (.askL .qa6 (.askR .qa6 (.ask1
    .qa5))))) .ask0 (.leaf .ask0 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa6
    (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.askR .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1
    .qa5))))) .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.askL .qa5
    (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa5
    (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1
    .qa5) (.leaf (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa5 (.ask1
    .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf
    (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askLR
    .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.ask1
    .qa5) (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askLR .qa5 (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))) (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askL
    .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.leaf
    .ask0 (.askR .qa6 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0
    leaves89))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 91 of the quiz tree. -/
def leaves91 : QuizTree :=
  (.leaf .ask0 (.askLR .qa5 (.askL .qa7 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5))) .ask0
    (.leaf (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa7 (.askR .qa6 (.ask1 .qa5))) (.leaf
    (.askL .qa7 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa7 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askLR
    .qa7 (.ask1 .qa5) (.ask1 .qa6)) (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askLR
    .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa6
    (.ask1 .qa5)) .ask0 (.askLR .qa7 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askLR
    .qa7 (.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5)) .ask0 (.leaf (.askL .qa7
    (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa5
    (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa7 (.askR
    .qa6 (.ask1 .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa5
    (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa7 (.askR
    .qa5 (.ask1 .qa5))) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa7 (.askR .qa6
    (.ask1 .qa5))) (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askLR .qa5 (.ask1
    .qa6) (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askR .qa7 (.askL .qa5
    (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa6) (.leaf (.ask1 .qa5) (.askL .qa5 (.askL
    .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) .ask0 (.leaf .ask0 (.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askR .qa7 (.askL .qa5 (.ask1
    .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa5 (.askL .qa7
    (.askR .qa5 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askR .qa7
    (.askL .qa5 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa7 (.askR .qa5 (.ask1
    .qa5))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa7 (.askR .qa5 (.ask1
    .qa5))) (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa7 (.askR .qa5 (.ask1
    .qa5)) (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.ask1 .qa5) (.askL .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)))
    .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.askR .qa5 (.askLR .qa6 (.ask1
    .qa6) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa6 (.ask1
    .qa5)) (.askLL .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5)))
    .ask0 (.leaf .ask0 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.askLR .qa5 (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa6))) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1
    .qa5)))) (.ask1 .qa6) (.leaf (.ask1 .qa6) (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6
    (.ask1 .qa5)) leaves90))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 92 of the quiz tree. -/
def leaves92 : QuizTree :=
  (.leaf (.askLR .qa8 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))) (.leaf (.ask1 .qa5) (.askL .qa7 (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))
    (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa6))) .ask0 (.leaf (.askLR .qa7 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5)) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 (.askLR
    .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1
    .qa5)) (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.askR .qa5 (.askLR .qa7 (.ask1
    .qa6) (.ask1 .qa5))) (.leaf (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5))
    (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa7
    (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.askL
    .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5))) (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa5 (.ask1 .qa5))
    (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf
    .ask0 (.askR .qa5 (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.askR .qa5 (.ask1
    .qa5)) (.leaf (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5))
    (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))
    (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))) .ask0
    (.leaf (.ask1 .qa5) (.askL .qa5 (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))) .ask0
    (.leaf .ask0 (.askR .qa5 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))
    (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) .ask0
    leaves91)))))))))))))))))))

/-- Leaf list 93 of the quiz tree. -/
def leaves93 : QuizTree :=
  (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1
    .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askLR .qa5 (.askR .qa5
    (.ask1 .qa5)) (.ask1 .qa6)) (.leaf .ask0 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))
    (.askL .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askR .qa5 (.askL .qa5
    (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6
    (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))
    (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.askL .qa5
    (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))) (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askR .qa6 (.askR
    .qa5 (.ask1 .qa5))) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1
    .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))
    .ask0 (.leaf (.ask1 .qa5) (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)))
    .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))
    (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5))
    (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0
    (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1
    .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5
    (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5
    (.askR .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa5
    (.askL .qa5 (.ask1 .qa5)))) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.askR
    .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5
    (.askL .qa5 (.ask1 .qa5))) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))) (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askLR .qa5
    (.ask1 .qa5) (.ask1 .qa5))) (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5
    (.askR .qa5 (.ask1 .qa5))) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa5
    (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.leaf (.ask1 .qa5)
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.askR .qa6
    (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askL .qa6 (.askL .qa5 (.askL .qa5
    (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))) (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 94 of the quiz tree. -/
def leaves94 : QuizTree :=
  (.leaf (.ask1 .qa5) (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)))) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) .ask0 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5))) leaves93))

/-- Leaf list 95 of the quiz tree. -/
def leaves95 : QuizTree :=
  (.leaf (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.leaf
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf
    (.askL .qa5 (.ask1 .qa5)) .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5
    (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 .nil))))

/-- Leaf list 96 of the quiz tree. -/
def leaves96 : QuizTree :=
  (.leaf (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0
    (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))) .ask0 .nil)))

/-- Leaf list 97 of the quiz tree. -/
def leaves97 : QuizTree :=
  (.leaf (.askLL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) .ask0 (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa5 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5))
    (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL
    .qa6 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf .ask0 (.askLR .qa6
    (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa6) (.leaf (.askLR .qa6 (.askL .qa6 (.ask1
    .qa5)) (.ask1 .qa5)) .ask0 .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1
    .qa5) (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askL .qa6
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))) (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1 .qa5))
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askRR .qa6 (.askLR .qa5 (.ask1
    .qa5) (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askLL .qa6 (.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.askRR .qa5 (.askR
    .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askRR
    .qa5 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askRR .qa5 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.askLL .qa5 (.askL .qa6 (.ask1
    .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askR .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5)
    (.leaf .ask0 (.askRR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.ask1
    .qa5)) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))) .ask0 .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askLR .qa6 (.askL
    .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))) (.ask1 .qa5) (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))) (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa5 (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.ask1 .qa5) (.askR .qa5 (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0
    (.ask1 .qa5) (.leaf (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 .ask0 (.leaf
    .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa5 (.ask1 .qa5))
    (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.ask1
    .qa5) (.askR .qa5 (.ask1 .qa5)) .ask0 .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 98 of the quiz tree. -/
def leaves98 : QuizTree :=
  (.leaf .ask0 (.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))))
    (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa6))) (.ask1 .qa5))) .ask0 .ask0 (.leaf (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.askL .qa6
    (.askL .qa6 (.ask1 .qa6)))) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6
    (.ask1 .qa6)))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askR .qa5 (.askRR .qa6 (.askLR .qa5 (.askR
    .qa6 (.ask1 .qa5)) (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.ask1
    .qa5) (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))) (.ask1 .qa5) (.leaf
    (.askLL .qa6 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) (.ask1 .qa5) (.askR .qa6
    (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5))))) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.askL .qa6
    (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa6
    (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askLL .qa6 (.askLR .qa5 (.askL
    .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askRR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) leaves97))))))))))))

/-- Leaf list 99 of the quiz tree. -/
def leaves99 : QuizTree :=
  (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.ask1 .qa5) (.leaf (.askL .qa6 (.askR
    .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.ask1 .qa5) (.leaf (.askLR .qa5 (.askL .qa5 (.ask1 .qa5))
    (.askL .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)) (.askR
    .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))
    (.leaf (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askL
    .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa5 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))
    (.ask1 .qa5) .ask0 (.leaf (.askLR .qa6 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1 .qa5)
    .ask0 (.leaf (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.ask1 .qa5) (.leaf
    .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))) .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.ask1 .qa5) (.askR .qa5 (.ask1
    .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))
    .ask0 (.ask1 .qa5) (.leaf (.askLR .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5))
    .ask0 .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5))
    (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR
    .qa5 (.askL .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askL .qa5
    (.ask1 .qa5))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))
    (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))
    .ask0 .ask0 (.leaf (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa5
    (.askL .qa6 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa6
    (.ask1 .qa5)) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))
    (.leaf (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    (.askLR .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.ask1 .qa5) .ask0 (.leaf
    .ask0 (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf
    .ask0 (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf
    .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5) (.ask1 .qa5) (.leaf (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)) (.ask1
    .qa5) .ask0 (.leaf (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 .ask0 (.leaf
    (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) .ask0
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 100 of the quiz tree. -/
def leaves100 : QuizTree :=
  (.leaf (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa6 (.ask1
    .qa5))) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) .ask0
    (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL
    .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.askL .qa6
    (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))
    .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6
    (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa6)
    (.leaf (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa6)) (.ask1 .qa5) .ask0 (.leaf (.askL
    .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa6 (.ask1 .qa6)) (.leaf (.askLR .qa5 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa6))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))
    (.ask1 .qa5) .ask0 (.leaf (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)))
    .ask0 .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5))
    (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.ask1 .qa5) (.askR .qa5
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa5 (.askL
    .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf
    (.ask1 .qa5) (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))
    .ask0 (.leaf (.askL .qa5 (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5
    (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1
    .qa5)) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa6
    (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askLR .qa5 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1
    .qa5)) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askRR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))
    (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))
    (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0
    (.ask1 .qa5) (.leaf (.askLR .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) .ask0
    .ask0 (.leaf (.ask1 .qa5) (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askLR
    .qa5 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 .ask0 (.leaf (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askL .qa5
    (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa5
    (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL
    .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))
    .ask0 leaves99))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 101 of the quiz tree. -/
def leaves101 : QuizTree :=
  (.leaf (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa6)) (.askL .qa6 (.ask1 .qa5)) .ask0
    (.leaf (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.askL .qa6 (.ask1 .qa5))
    (.leaf (.askLR .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))) .ask0
    .ask0 (.leaf (.ask1 .qa5) (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6)) (.ask1 .qa6)
    (.leaf (.askLR .qa5 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa6))) (.ask1 .qa6)) .ask0
    .ask0 (.leaf (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5)
    (.leaf (.askLR .qa5 (.askL .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5)) .ask0
    .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)
    (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0
    (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf
    (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf
    (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) (.ask1 .qa5) .ask0 (.leaf
    .ask0 (.askR .qa5 (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6))) (.askL .qa5 (.ask1
    .qa5)) (.leaf (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))
    (.ask1 .qa5) (.leaf (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa5
    (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6
    (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5)))) .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0
    (.ask1 .qa5) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))) .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))))) .ask0
    (.ask1 .qa5) (.leaf (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1
    .qa5)) .ask0 (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))) (.leaf (.askL .qa6 (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5))))) .ask0 (.ask1
    .qa5) (.leaf (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5))
    .ask0 (.leaf (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))
    .ask0 (.leaf (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))
    (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.leaf (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5)) .ask0
    (.leaf (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askL
    .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askLR .qa6 (.askL .qa5
    (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 .ask0 (.leaf (.ask1 .qa5) (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askLR .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.ask1 .qa5)) .ask0 .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa6 (.ask1
    .qa5)) .ask0 (.leaf (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))) .ask0
    .ask0 (.leaf (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR
    .qa6 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.ask1
    .qa5)) .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))
    leaves100))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 102 of the quiz tree. -/
def leaves102 : QuizTree :=
  (.leaf (.askLR .qa5 (.askL .qa7 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5))) .ask0 .ask0
    (.leaf (.ask1 .qa5) (.askR .qa7 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf
    (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.askL .qa7 (.ask1 .qa5)) (.leaf (.askLR
    .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa7 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa6)) (.leaf (.askLR .qa5 (.ask1
    .qa5) (.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askLR .qa7
    (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa7 (.askL
    .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5)) .ask0 .ask0 (.leaf (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5) (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa5 (.ask1
    .qa5) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.askL .qa5
    (.ask1 .qa5))) .ask0 (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askR .qa5 (.askR .qa7
    (.askL .qa6 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.askR .qa7
    (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askL .qa6
    (.ask1 .qa5))) .ask0 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) (.leaf (.ask1 .qa5) (.askR .qa5
    (.ask1 .qa5)) (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa5 (.askL .qa5 (.ask1
    .qa5)) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) .ask0 .ask0 (.leaf (.askLR .qa5 (.ask1 .qa6)
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5))
    (.ask1 .qa6) (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa7
    (.askR .qa5 (.ask1 .qa5))))) .ask0 (.ask1 .qa5) (.leaf (.askLR .qa5 (.askL .qa5 (.ask1 .qa5))
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) .ask0 .ask0 (.leaf (.ask1 .qa5) (.askR .qa5 (.ask1
    .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    .ask0 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.leaf (.askR .qa5 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5)))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1
    .qa5)))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) (.leaf (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa5
    (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.askL .qa7
    (.askR .qa5 (.ask1 .qa5))) (.leaf (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1
    .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askLR .qa5 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.ask1
    .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa7 (.askL
    .qa5 (.ask1 .qa5))) (.leaf (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.ask1
    .qa5) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf
    (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))) .ask0 .ask0 (.leaf .ask0
    (.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))) (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)) (.leaf (.askLL .qa5 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1
    .qa5))) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLL .qa6 (.askLR .qa5 (.askR .qa6
    (.ask1 .qa5)) (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.askLR
    .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askR
    .qa5 (.askL .qa6 (.ask1 .qa5))) (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6))) .ask0
    (.leaf (.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa6) (.askR .qa5 (.ask1
    .qa5)) (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa6)
    leaves101))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 103 of the quiz tree. -/
def leaves103 : QuizTree :=
  (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askLR .qa8 (.askR .qa5 (.ask1 .qa5)) (.ask1
    .qa5)) (.leaf (.askL .qa7 (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5)))
    .ask0 (.ask1 .qa5) (.leaf (.askLR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa6))) .ask0 .ask0 (.leaf (.askL .qa5 (.askL .qa6 (.ask1
    .qa5))) (.ask1 .qa5) (.askLR .qa7 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf (.askLR .qa5
    (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5))
    .ask0 (.leaf .ask0 (.askR .qa5 (.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5))) (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) (.askL .qa7
    (.askR .qa6 (.ask1 .qa5))) (.leaf (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa7 (.askL
    .qa6 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa7 (.askR .qa5
    (.ask1 .qa5))))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))
    (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa7 (.askLR .qa5
    (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.askL .qa5 (.ask1 .qa5))) .ask0 (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.leaf
    (.askR .qa5 (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.askR .qa5 (.ask1 .qa5))
    .ask0 (.leaf (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)
    (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) .ask0
    (.leaf (.askL .qa6 (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))) .ask0 (.ask1 .qa5)
    (.leaf (.askL .qa5 (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))) .ask0 (.ask1 .qa5)
    (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) .ask0
    (.leaf (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.askL .qa5 (.ask1 .qa5))
    leaves102)))))))))))))))))))

/-- Leaf list 104 of the quiz tree. -/
def leaves104 : QuizTree :=
  (.leaf (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa6)) (.leaf (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6))) (.askL .qa6 (.ask1 .qa5))
    (.ask1 .qa5) (.leaf (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1
    .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))) (.leaf (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1
    .qa5)) (.leaf (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)
    (.leaf (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) .ask0 .ask0 (.leaf
    (.askR .qa5 (.ask1 .qa5)) (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf
    (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf
    (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askLR
    .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askLR
    .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))) .ask0 .ask0 (.leaf (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0
    (.askL .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.ask1
    .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5)) (.leaf
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5
    (.askL .qa5 (.ask1 .qa5))) .ask0 (.askL .qa5 (.ask1 .qa5)) .nil)))))))))))))))))))

/-- Leaf list 105 of the quiz tree. -/
def leaves105 : QuizTree :=
  (.leaf (.askL .qa5 (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa6))) .ask0
    (.askL .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa6))) (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL
    .qa6 (.ask1 .qa5))))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa6 (.askLL .qa6 (.askLR
    .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5)) .ask0 (.ask1 .qa5) (.leaf (.askL
    .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLL
    .qa6 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5)
    (.leaf .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))
    (.ask1 .qa5) (.leaf (.askLL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) .ask0
    (.ask1 .qa5) (.leaf .ask0 (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))))
    (.ask1 .qa5) (.leaf (.askL .qa5 (.askLL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.askL .qa6
    (.ask1 .qa5)) (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askL .qa6 (.ask1 .qa5))
    (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))) .ask0 (.leaf
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.ask1 .qa6) (.leaf .ask0 (.askLR
    .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa5
    (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa6
    (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askLL .qa6 (.askLR
    .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askRR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa5 (.askLL
    .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLL .qa5 (.askL
    .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askRR .qa5
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askLL .qa5 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0
    (.askL .qa6 (.ask1 .qa5)) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) .ask0
    (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR
    .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa5 (.ask1
    .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf .ask0 (.askRR .qa5 (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    .ask0 (.ask1 .qa5) .nil))))))))))))))))))))))))))))))))))))

/-- Leaf list 106 of the quiz tree. -/
def leaves106 : QuizTree :=
  (.leaf (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))) (.ask1 .qa5)
    (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) .ask0 (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5))
    (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.askR .qa6 (.ask1 .qa5))
    (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))
    (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))
    (.leaf .ask0 (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL
    .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa5
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1
    .qa5) (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))
    (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askL .qa6
    (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5)
    (.leaf (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf .ask0
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askLR .qa5 (.askL
    .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))
    .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) (.ask1
    .qa5) (.leaf (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf
    .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askLR .qa6
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0
    (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6
    (.ask1 .qa5)) (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5))
    (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL
    .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLL .qa5 (.askL .qa5
    (.askL .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.ask1 .qa5)
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 107 of the quiz tree. -/
def leaves107 : QuizTree :=
  (.leaf .ask0 (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)))
    (.ask1 .qa5) (.leaf (.askL .qa6 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))
    (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0
    (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6
    (.askR .qa6 (.ask1 .qa6))) (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askL .qa6
    (.askL .qa6 (.ask1 .qa6))) (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6
    (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askL .qa6 (.ask1 .qa5))
    (.leaf .ask0 (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5)
    (.leaf (.askL .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) .ask0 (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.ask1 .qa5)
    leaves106)))))))))))))

/-- Leaf list 108 of the quiz tree. -/
def leaves108 : QuizTree :=
  (.leaf (.askL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askL .qa6 (.ask1
    .qa5)) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askLR .qa5 (.askR .qa5 (.ask1 .qa5))
    (.ask1 .qa6)) .ask0 (.leaf (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa5
    (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5))))
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1
    .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa6
    (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))
    (.ask1 .qa5) (.ask1 .qa5) (.leaf (.askL .qa6 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))
    (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))) (.leaf (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1
    .qa5) (.ask1 .qa5) (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))) .ask0 (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askL
    .qa6 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))) .ask0 (.leaf (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.ask1
    .qa5) (.leaf (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.askL .qa6 (.ask1
    .qa5)) (.leaf (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) .ask0 (.ask1
    .qa5) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))
    (.leaf (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) .ask0
    (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    (.leaf (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1
    .qa5)) (.leaf (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.askL .qa5
    (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))
    (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5))))
    (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0
    (.askL .qa5 (.ask1 .qa5)) (.leaf (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.askL .qa5
    (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askL
    .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) (.askL
    .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))) (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) .ask0
    (.leaf (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.ask1 .qa5) (.leaf .ask0 (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.ask1 .qa5) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa5
    (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0
    (.ask1 .qa5) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) .ask0
    (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.leaf .ask0
    (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5))
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 109 of the quiz tree. -/
def leaves109 : QuizTree :=
  (.leaf (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))) .ask0
    (.ask1 .qa5) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))
    (.askL .qa6 (.ask1 .qa5)) leaves108))

/-- Leaf list 110 of the quiz tree. -/
def leaves110 : QuizTree :=
  (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5))))) (.ask1 .qa5) (.leaf
    (.askR .qa5 (.ask1 .qa5)) (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf
    (.askR .qa5 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf
    (.ask1 .qa5) (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0
    (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askR .qa6
    (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5)
    (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askL .qa6
    (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.askL .qa6
    (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa6 (.ask1 .qa5)) (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR
    .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1
    .qa5))) .ask0 (.leaf (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1 .qa5))
    (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL
    .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5 (.ask1
    .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf (.askLL .qa5
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR
    .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa6 (.ask1
    .qa5) (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0
    (.askR .qa5 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1
    .qa5) (.leaf (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf
    .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6 (.ask1
    .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5
    (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL
    .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askLL
    .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5))
    .nil))))))))))))))))))))))))))))))))))))))))

/-- Leaf list 111 of the quiz tree. -/
def leaves111 : QuizTree :=
  (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askLR .qa8 (.ask1 .qa5) (.askL .qa5 (.ask1
    .qa5))) (.leaf .ask0 (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askLR .qa7 (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa6))) .ask0 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.leaf .ask0 (.askR .qa7
    (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askR
    .qa6 (.ask1 .qa5)) (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa5
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR
    .qa6 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))) (.ask1 .qa5) (.leaf .ask0 (.askR
    .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa7
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR
    .qa7 (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) .ask0 (.leaf (.ask1
    .qa5) (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0
    (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5
    (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa6))) .ask0 (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askRR .qa5 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa6)))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askRR .qa6 (.askLR .qa5 (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa6) (.askR .qa6
    (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa6
    (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6
    (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5))) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf (.ask1 .qa5) (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.ask1 .qa5) (.askLR .qa6
    (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5))
    (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.ask1 .qa5) (.askR .qa6
    (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) .ask0 (.leaf (.askL .qa5 (.askLR .qa5
    (.ask1 .qa6) (.askL .qa5 (.ask1 .qa6)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askLL .qa6
    (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5))) (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) .ask0
    leaves110))))))))))))))))))))))))))))

/-- Leaf list 112 of the quiz tree. -/
def leaves112 : QuizTree :=
  (.leaf .ask0 (.askR .qa7 (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5)))
    (.ask1 .qa5) (.leaf (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5)) .ask0
    (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) .ask0
    (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0
    (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) .ask0 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa5 (.askLL .qa5 (.askL .qa5 (.ask1
    .qa5))) (.ask1 .qa5)) .ask0 (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askL .qa5 (.askR
    .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa6
    (.ask1 .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))
    .ask0 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))
    .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa6
    (.ask1 .qa5)) (.leaf (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa5
    (.ask1 .qa5)) (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5))
    .nil))))))))))))))))

/-- Leaf list 113 of the quiz tree. -/
def leaves113 : QuizTree :=
  (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa5 (.ask1 .qa5)) (.leaf
    (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5)) (.leaf
    .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.askL .qa5 (.ask1 .qa5))) .ask0 (.askR .qa5 (.ask1 .qa5)) .nil))))

/-- Leaf list 114 of the quiz tree. -/
def leaves114 : QuizTree :=
  (.leaf (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1
    .qa5) (.leaf (.ask1 .qa5) (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6))) (.askL .qa6
    (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))
    (.ask1 .qa5) (.leaf (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)) (.ask1
    .qa5) (.leaf (.askR .qa6 (.ask1 .qa5)) (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))
    .ask0 (.leaf (.ask1 .qa5) (.askR .qa5 (.askL .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))
    (.leaf .ask0 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf
    .ask0 (.askR .qa5 (.ask1 .qa5)) (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.leaf
    (.ask1 .qa5) (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf
    (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) (.leaf (.ask1
    .qa5) (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0
    (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))
    (.ask1 .qa5) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf
    .ask0 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.ask1 .qa5)) (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) .ask0 .nil)))))))))))))))))))

/-- Leaf list 115 of the quiz tree. -/
def leaves115 : QuizTree :=
  (.leaf .ask0 (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))) (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))) .ask0 (.leaf
    .ask0 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 .nil)))

/-- Leaf list 116 of the quiz tree. -/
def leaves116 : QuizTree :=
  (.leaf .ask0 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))) (.ask1 .qa5) (.leaf
    .ask0 (.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf
    (.askLL .qa6 (.askLR .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5))))
    .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askL .qa6 (.ask1
    .qa5))))) (.ask1 .qa5) (.leaf (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.askL .qa5
    (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR
    .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askR .qa5 (.ask1
    .qa5)))) (.ask1 .qa5) (.leaf (.askLR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5))
    .ask0 .ask0 (.leaf (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    (.askL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) .ask0 .ask0 (.leaf .ask0
    (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa6 (.askL .qa5
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.askL .qa6 (.askL .qa6 (.askLR
    .qa5 (.ask1 .qa5) (.ask1 .qa5)))) .ask0 .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5)) (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1
    .qa5) .ask0 (.leaf .ask0 (.askR .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5)
    (.leaf (.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR
    .qa5 (.ask1 .qa5)) (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf .ask0 (.askR .qa6 (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))) .ask0 .ask0 (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 .ask0
    (.leaf (.askL .qa5 (.ask1 .qa5)) (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))) .ask0 (.leaf (.askL .qa5 (.askLR .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1
    .qa5))) (.ask1 .qa5) .ask0 (.leaf .ask0 (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))))) (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.ask1
    .qa5) (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5
    (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))) .ask0 .ask0 (.leaf (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) .ask0
    .nil))))))))))))))))))))))))))))))

/-- Leaf list 117 of the quiz tree. -/
def leaves117 : QuizTree :=
  (.leaf (.askLR .qa5 (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5)) .ask0
    .ask0 (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))
    .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) .ask0 (.ask1
    .qa5) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))
    .ask0 (.leaf (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))
    (.leaf (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) .ask0
    (.leaf (.askL .qa5 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa6) (.leaf
    (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa6)) (.ask1 .qa5) .ask0 (.leaf
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)) (.leaf (.askLR
    .qa6 (.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5)) .ask0 .ask0 (.leaf
    (.askLR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 .ask0 (.leaf (.ask1
    .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askR .qa5 (.ask1 .qa5))
    (.askR .qa5 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.askL
    .qa5 (.askR .qa6 (.ask1 .qa5))))) .ask0 (.ask1 .qa5) (.leaf (.askL .qa5 (.ask1 .qa5)) (.askR
    .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa5 (.askL .qa5 (.ask1 .qa5))
    (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.askLR .qa6
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askLR .qa6 (.ask1 .qa5)
    (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.askR .qa5
    (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askLR .qa5 (.askL .qa5 (.askR .qa6 (.ask1
    .qa5))) (.ask1 .qa5)) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.askLR .qa6 (.askL .qa5 (.ask1
    .qa5)) (.ask1 .qa5))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLR .qa6 (.ask1
    .qa5) (.askR .qa5 (.ask1 .qa5))) .ask0 (.leaf (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1
    .qa5)) (.askL .qa6 (.ask1 .qa5)) .ask0 (.leaf (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR
    .qa5 (.ask1 .qa5)) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))) (.askR
    .qa5 (.ask1 .qa5)) .ask0 (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))
    (.askL .qa5 (.ask1 .qa5)) (.leaf (.askLR .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.ask1
    .qa5)) .ask0 .ask0 (.leaf (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)
    (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR
    .qa5 (.ask1 .qa5)) (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 (.leaf (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) .ask0 (.leaf (.askLR .qa6 (.askL .qa5 (.askL .qa5
    (.ask1 .qa5))) (.ask1 .qa5)) .ask0 .ask0 (.leaf (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1
    .qa5)) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)) (.ask1
    .qa5) (.leaf (.askLR .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)) .ask0 .ask0
    (.leaf (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf (.askL .qa5
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askR .qa5 (.ask1 .qa5))
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) .ask0 .nil)))))))))))))))))))))))))))))))))))))))

/-- Leaf list 118 of the quiz tree. -/
def leaves118 : QuizTree :=
  (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.askL .qa5 (.ask1 .qa5)) (.leaf
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) .ask0 .nil))

/-- Leaf list 119 of the quiz tree. -/
def leaves119 : QuizTree :=
  (.leaf (.askL .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf
    .ask0 (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))))) (.ask1 .qa5) (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))))
    .ask0 (.ask1 .qa5) (.leaf (.askR .qa5 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.askR .qa6
    (.ask1 .qa5))) .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.askL
    .qa6 (.ask1 .qa5)) (.leaf (.askLR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5))
    .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5)))) .ask0 (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))) .ask0 (.leaf
    .ask0 (.askR .qa6 (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)))) .ask0 (.leaf (.askL
    .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askL .qa6 (.ask1 .qa5)) (.leaf (.askL .qa5
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa6
    (.askL .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa5
    (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))) .ask0 (.leaf (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))) .ask0
    (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.ask1 .qa5)
    .nil)))))))))))))))))

/-- Leaf list 120 of the quiz tree. -/
def leaves120 : QuizTree :=
  (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))) (.ask1 .qa5) (.leaf
    (.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))) .ask0 (.ask1 .qa5) (.leaf
    .ask0 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa5
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) .ask0 (.ask1 .qa5) (.leaf .ask0 (.askR .qa5 (.askR .qa5
    (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))) .ask0 (.ask1 .qa5) .nil))))))

/-- Leaf list 121 of the quiz tree. -/
def leaves121 : QuizTree :=
  (.leaf (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0
    (.leaf (.ask1 .qa5) (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)) (.leaf
    .ask0 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) .ask0
    (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) .ask0 (.askR .qa5 (.ask1 .qa5))
    (.leaf (.askL .qa5 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) .ask0 (.leaf .ask0
    (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0 .nil))))))

/-- Leaf list 122 of the quiz tree. -/
def leaves122 : QuizTree :=
  (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))) .ask0 .nil)

/-- Leaf list 123 of the quiz tree. -/
def leaves123 : QuizTree :=
  (.leaf (.askL .qa6 (.askLR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5))) .ask0 .ask0
    (.leaf (.askLR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.ask1 .qa5) .ask0
    (.leaf (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))) (.ask1 .qa5) (.leaf
    (.askL .qa5 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.askL .qa5
    (.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.ask1 .qa5) (.askR
    .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) .ask0 (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa5
    (.askL .qa5 (.ask1 .qa5))))) .ask0 .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.ask1 .qa5) .ask0 (.leaf (.askL .qa5 (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))) .ask0 (.leaf (.askL .qa5 (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))) .ask0
    .ask0 (.leaf (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) .ask0
    .nil))))))))))))

/-- Leaf list 124 of the quiz tree. -/
def leaves124 : QuizTree :=
  (.leaf (.askLR .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.ask1 .qa5) .ask0
    (.leaf (.askL .qa5 (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5) (.leaf
    (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5) (.ask1 .qa5) (.leaf (.askLR
    .qa5 (.ask1 .qa5) (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1 .qa5))) .ask0 .nil))))

/-- Leaf list 125 of the quiz tree. -/
def leaves125 : QuizTree :=
  (.leaf .ask0 (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))) .ask0
    (.leaf (.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))) .ask0 (.ask1 .qa5)
    (.leaf .ask0 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))) .ask0 .nil)))

/-- Leaf list 126 of the quiz tree. -/
def leaves126 : QuizTree :=
  (.leaf .ask0 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))) .ask0
    .nil)

/-- The quiz tree of the 633 configurations, as data. -/
def tree : QuizTree :=
  (.hubNode (.node (.node (.node leaves0 leaves1 leaves2 leaves3) (.node leaves4 leaves5 leaves7
    leaves9) (.node leaves10 leaves12 leaves18 leaves23) (.node leaves24 leaves25 leaves27
    leaves28)) (.node (.node leaves29 leaves30 leaves32 leaves33) (.node leaves34 leaves35 leaves37
    leaves39) (.node leaves41 leaves43 leaves47 leaves49) (.node leaves51 leaves53 leaves54 .nil))
    (.node (.node leaves55 leaves57 leaves63 leaves65) (.node leaves67 leaves69 leaves73 leaves74)
    (.node leaves80 leaves84 leaves86 leaves87) (.node leaves92 leaves94 leaves95 .nil)) (.node
    (.node leaves96 leaves98 leaves103 leaves104) (.node leaves105 leaves107 leaves109 .nil) (.node
    leaves111 leaves112 leaves113 .nil) (.node leaves114 .nil .nil .nil))) (.node (.node leaves115
    leaves116 leaves117 leaves118) (.node leaves119 leaves120 .nil .nil) (.node leaves121 .nil .nil
    .nil) (.node .nil .nil .nil .nil)) (.node (.node leaves122 leaves123 leaves124 .nil) (.node
    leaves125 .nil .nil .nil) (.node .nil .nil .nil .nil) (.node .nil .nil .nil .nil)) (.node
    (.node leaves126 .nil .nil .nil) (.node .nil .nil .nil .nil) (.node .nil .nil .nil .nil) (.node
    .nil .nil .nil .nil)))

/-- The buckets of leaf list 0 of the quiz tree: `bucketize (chainList leaves0)`. -/
def bleaves0 : QuizBuckets :=
  [(0, [(0, [(5, [((.ask1 .qa5), .ask0, .ask0)])]), (5, [(0, [(.ask0, (.ask1 .qa5), .ask0)])])]),
    (5, [(0, [(0, [(.ask0, .ask0, (.ask1 .qa5))])])])]

/-- The buckets of leaf list 1 of the quiz tree: `bucketize (chainList leaves1)`. -/
def bleaves1 : QuizBuckets :=
  [(0, [(0, [(5, [((.ask1 .qa5), .ask0, .ask0)])]), (5, [(25, [((.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))), (.ask1 .qa5), .ask0)])])])]

/-- The buckets of leaf list 2 of the quiz tree: `bucketize (chainList leaves2)`. -/
def bleaves2 : QuizBuckets :=
  [(0, [(0, [(5, [((.askR .qa5 (.ask1 .qa5)), .ask0, .ask0)])])]), (15, [(5, [(0, [(.ask0, (.ask1
    .qa5), (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 3 of the quiz tree: `bucketize (chainList leaves3)`. -/
def bleaves3 : QuizBuckets :=
  [(0, [(0, [(5, [((.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0, .ask0), ((.askR .qa5
    (.askR .qa5 (.ask1 .qa5))), .ask0, .ask0)])])]), (15, [(5, [(0, [(.ask0, (.ask1 .qa5), (.askLL
    .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))))])])])]

/-- The buckets of leaf list 4 of the quiz tree: `bucketize (chainList leaves4)`. -/
def bleaves4 : QuizBuckets :=
  [(5, [(0, [(0, [(.ask0, .ask0, (.ask1 .qa5))])])]), (25, [(0, [(5, [((.ask1 .qa5), .ask0, (.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 5 of the quiz tree: `bucketize (chainList leaves5)`. -/
def bleaves5 : QuizBuckets :=
  [(0, [(5, [(5, [((.ask1 .qa5), (.ask1 .qa5), .ask0)]), (25, [((.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))), (.ask1 .qa5), .ask0)]), (26, [((.askRR .qa6 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5),
    .ask0)])]), (6, [(5, [((.ask1 .qa5), (.askR .qa6 (.ask1 .qa6)), .ask0), ((.ask1 .qa5), (.askR
    .qa6 (.ask1 .qa5)), .ask0)])]), (15, [(5, [((.ask1 .qa5), (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))), .ask0)])]), (16, [(5, [((.ask1 .qa5), (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))),
    .ask0)])])]), (5, [(0, [(0, [(.ask0, .ask0, (.ask1 .qa5))])])]), (6, [(0, [(0, [(.ask0, .ask0,
    (.askL .qa6 (.askR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askR .qa6
    (.askL .qa6 (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askL .qa6 (.askR .qa6
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askR .qa6 (.askL .qa6 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))))), (.ask0, .ask0, (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0,
    (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askL .qa6 (.askR .qa6
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.ask0, .ask0, (.askR .qa6 (.askL .qa6 (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5)))))), (.ask0, .ask0, (.askL .qa6 (.askRR .qa6 (.askL .qa5 (.ask1
    .qa5))))), (.ask0, .ask0, (.askR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))))), (.ask0, .ask0,
    (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))),
    (.ask0, .ask0, (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))))]), (5, [((.ask1 .qa5),
    .ask0, (.askR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5)))))])]), (5, [(0, [(.ask0, (.ask1
    .qa5), (.askL .qa6 (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))))])])]), (26, [(0, [(5, [((.ask1
    .qa5), .ask0, (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 7 of the quiz tree: `bucketize (chainList leaves7)`. -/
def bleaves7 : QuizBuckets :=
  [(0, [(0, [(6, [((.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))),
    .ask0, .ask0), ((.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))),
    .ask0, .ask0)])]), (5, [(5, [((.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask1
    .qa5), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5), .ask0)]), (6, [((.askR .qa6 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askRR .qa6
    (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))),
    (.ask1 .qa5), .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))),
    (.ask1 .qa5), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), .ask0)]), (26, [((.askRR .qa6
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.ask1 .qa5), .ask0)])]), (6, [(5,
    [((.askR .qa5 (.askL .qa6 (.ask1 .qa6))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1
    .qa5)), (.askR .qa6 (.ask1 .qa5)), .ask0)]), (6, [((.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5))), (.ask1 .qa6), .ask0)]), (25, [((.askRR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askR .qa6
    (.ask1 .qa5)), .ask0)]), (26, [((.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5))), (.askR .qa6 (.ask1 .qa5)), .ask0)])]), (15, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5))), .ask0)])]), (16, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askLL .qa6
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askLL .qa6 (.askR
    .qa5 (.ask1 .qa5))), .ask0)])])]), (5, [(0, [(0, [(.ask0, .ask0, (.askL .qa5 (.askL .qa6 (.askL
    .qa6 (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))))))), (.ask0, .ask0, (.askLR .qa5
    (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5))), (.ask0, .ask0, (.askL .qa5 (.askR .qa6 (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5)))))), (.ask0, .ask0, (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), (.ask0,
    .ask0, (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))), (.ask0, .ask0, (.askL .qa5 (.ask1
    .qa5)))]), (5, [((.ask1 .qa5), .ask0, (.ask1 .qa5))]), (6, [((.askR .qa6 (.askR .qa6 (.askR .qa6
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5))])]), (5, [(6, [((.askL .qa6 (.ask1 .qa6)),
    (.ask1 .qa5), (.ask1 .qa5))])])]), (6, [(0, [(0, [(.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5)
    (.askL .qa6 (.askL .qa6 (.ask1 .qa6))))), (.ask0, .ask0, (.askL .qa6 (.askR .qa6 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askL .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5)))))), (.ask0, .ask0, (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), (.ask0,
    .ask0, (.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askL .qa6 (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.ask0, .ask0,
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))]), (5, [((.ask1 .qa5), .ask0, (.askL .qa6 (.askR .qa6
    (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askL .qa6 (.askR .qa6 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5)))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))))),
    ((.ask1 .qa5), .ask0, (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))))])]), (5, [(0,
    [(.ask0, (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askR .qa6 (.ask1
    .qa5)), (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6
    (.ask1 .qa5)))])])]), (15, [(5, [(0, [(.ask0, (.ask1 .qa5), (.askLL .qa5 (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askLL .qa5 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.ask1
    .qa5), (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))))])])]), (16, [(5, [(0, [(.ask0, (.ask1 .qa5),
    (.askLL .qa6 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))))])])]), (26, [(0, [(5,
    [((.askR .qa5 (.ask1 .qa5)), .ask0, (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 9 of the quiz tree: `bucketize (chainList leaves9)`. -/
def bleaves9 : QuizBuckets :=
  [(0, [(5, [(5, [((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askR
    .qa5 (.ask1 .qa5))), (.ask1 .qa5), .ask0)]), (6, [((.askLR .qa6 (.ask1 .qa5) (.askRR .qa6
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askLR .qa6
    (.ask1 .qa5) (.askRR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askR .qa5
    (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5),
    .ask0)]), (25, [((.askRR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0)]),
    (26, [((.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)))), (.ask1
    .qa5), .ask0), ((.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))), (.ask1
    .qa5), .ask0), ((.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))), (.ask1
    .qa5), .ask0)])]), (6, [(5, [((.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5))))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askRR .qa6 (.askLR .qa5
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5
    (.askLR .qa6 (.ask1 .qa6) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))), (.askR .qa6 (.ask1 .qa5)),
    .ask0), ((.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0),
    ((.askR .qa5 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0),
    ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askRR
    .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa5
    (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), .ask0)]), (6, [((.askLR .qa6 (.ask1 .qa5) (.askR .qa5
    (.ask1 .qa5))), (.ask1 .qa6), .ask0)]), (25, [((.askRR .qa5 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0)])])]), (5, [(0, [(0, [(.ask0, .ask0, (.askL .qa5
    (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)))), (.ask0, .ask0, (.askL .qa5
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))), (.ask0, .ask0, (.askL .qa5 (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))))),
    (.ask0, .ask0, (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))))), (.ask0, .ask0, (.askL .qa5
    (.askL .qa5 (.ask1 .qa5))))]), (5, [((.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))),
    .ask0, (.ask1 .qa5)), ((.ask1 .qa5), .ask0, (.askL .qa5 (.ask1 .qa5))), ((.askR .qa5 (.ask1
    .qa5)), .ask0, (.ask1 .qa5))]), (6, [((.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1
    .qa6)))), .ask0, (.ask1 .qa5))]), (25, [((.askRR .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR
    .qa5 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.askL .qa5 (.askLL .qa5 (.askL .qa6
    (.ask1 .qa5)))))])])]), (6, [(0, [(0, [(.ask0, .ask0, (.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))),
    (.ask0, .ask0, (.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askL .qa6
    (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.askL .qa5 (.ask1 .qa5))
    (.ask1 .qa5)))]), (5, [((.ask1 .qa5), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6
    (.ask1 .qa6))))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askL .qa6 (.ask1 .qa5)))])]), (5, [(0,
    [(.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askL
    .qa6 (.askL .qa5 (.ask1 .qa5))))]), (25, [((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.ask1
    .qa5), (.askL .qa6 (.ask1 .qa5)))])])]), (15, [(5, [(0, [(.ask0, (.ask1 .qa5), (.askLL .qa5
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askLL .qa5 (.askL .qa5 (.askL
    .qa5 (.ask1 .qa5)))))]), (5, [((.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))))]), (6, [((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))))])]), (6, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5)), (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5))))])])]), (16, [(5, [(0, [(.ask0, (.ask1 .qa5), (.askLL .qa6
    (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5),
    (.askLL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.ask0, (.ask1 .qa5),
    (.askLL .qa6 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))))])]), (6, [(5, [((.ask1
    .qa5), (.askR .qa6 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))))))])])])]

/-- The buckets of leaf list 10 of the quiz tree: `bucketize (chainList leaves10)`. -/
def bleaves10 : QuizBuckets :=
  [(0, [(15, [(5, [((.ask1 .qa5), (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)])])]), (5, [(0,
    [(0, [(.ask0, .ask0, (.askR .qa5 (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 12 of the quiz tree: `bucketize (chainList leaves12)`. -/
def bleaves12 : QuizBuckets :=
  [(0, [(5, [(5, [((.ask1 .qa5), (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0),
    ((.ask1 .qa5), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askL .qa5
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1
    .qa5)), .ask0)]), (25, [((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)),
    .ask0)]), (26, [((.askRR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), (.askL .qa5 (.ask1
    .qa5)), .ask0), ((.askRR .qa6 (.askL .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0)])]),
    (6, [(0, [(.ask0, (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa6 (.ask1
    .qa5))), .ask0), (.ask0, (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa5 (.ask1
    .qa5))), .ask0)]), (5, [((.ask1 .qa5), (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))),
    .ask0), ((.ask1 .qa5), (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)),
    .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askL
    .qa6 (.ask1 .qa5)), .ask0)]), (6, [((.ask1 .qa6), (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5)), .ask0)])]), (15, [(6, [((.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askL .qa6 (.ask1
    .qa5))), .ask0)])]), (16, [(5, [((.ask1 .qa5), (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL
    .qa6 (.ask1 .qa5)))), .ask0)]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askLL .qa6 (.askLR .qa5
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))), .ask0)])])]), (6, [(0, [(0, [(.ask0, .ask0, (.askR
    .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askLR .qa6 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5))), (.ask0, .ask0, (.askR .qa6 (.askL .qa6 (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askR .qa6 (.askL .qa6 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))),
    (.ask0, .ask0, (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askR .qa6
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askR .qa6 (.askL .qa6 (.askL .qa5
    (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.ask0,
    .ask0, (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.ask0, .ask0,
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))]), (5, [((.ask1 .qa5), .ask0, (.askR .qa6 (.ask1
    .qa5)))]), (6, [((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))),
    ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.ask1
    .qa5), (.askR .qa6 (.askL .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))))), (.ask0, (.ask1 .qa5),
    (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askR .qa6 (.askL
    .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askRR .qa6
    (.askL .qa5 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))))])])]), (16, [(5, [(0, [(.ask0, (.askL .qa5 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa6
    (.ask1 .qa5))))])])]), (25, [(0, [(5, [((.ask1 .qa5), .ask0, (.askRR .qa5 (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askRR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.ask1
    .qa5), .ask0, (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))])])]), (26, [(0, [(5, [((.ask1 .qa5),
    .ask0, (.askRR .qa6 (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))))])])])]

/-- The buckets of leaf list 18 of the quiz tree: `bucketize (chainList leaves18)`. -/
def bleaves18 : QuizBuckets :=
  [(0, [(5, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0),
    ((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1
    .qa5)), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (6, [((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askR
    .qa7 (.askL .qa6 (.ask1 .qa5)))), .ask0), ((.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askLR .qa5
    (.ask1 .qa6) (.askL .qa5 (.ask1 .qa6))), .ask0), ((.askR .qa6 (.askRR .qa6 (.askL .qa5 (.ask1
    .qa5)))), (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)), .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askRR
    .qa5 (.askL .qa6 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askL .qa6
    (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))), (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL
    .qa5 (.ask1 .qa5)), .ask0)]), (7, [((.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), (.askL
    .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa7 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)),
    .ask0), ((.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR
    .qa7 (.askL .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (25, [((.askRR .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askRR .qa5 (.askR .qa6 (.ask1
    .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (26, [((.askRR .qa6 (.askLR .qa5 (.askR .qa5
    (.ask1 .qa5)) (.ask1 .qa6))), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (27, [((.askRR .qa7 (.askLR
    .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0)])]), (6, [(5,
    [((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))),
    .ask0), ((.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6)), (.askL .qa6 (.ask1 .qa5)),
    .ask0), ((.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa6 (.askLL .qa6 (.askR .qa5 (.ask1
    .qa5)))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askLR .qa6 (.askLL .qa5 (.askR .qa6 (.ask1
    .qa5))) (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.ask1
    .qa5))), .ask0), ((.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa6 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0)]), (6,
    [((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.askL
    .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa6
    (.ask1 .qa5)), .ask0)]), (7, [((.askR .qa7 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5)), .ask0)]), (25, [((.askRR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)),
    .ask0)]), (27, [((.askRR .qa7 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1
    .qa5))))), (.askL .qa6 (.ask1 .qa5)), .ask0)])]), (7, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askL
    .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa7
    (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa6)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa7 (.askR .qa5 (.ask1 .qa5))), .ask0),
    ((.askR .qa5 (.ask1 .qa5)), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), .ask0)]), (6, [((.askR .qa6
    (.ask1 .qa5)), (.askL .qa7 (.askR .qa5 (.ask1 .qa5))), .ask0)])]), (15, [(5, [((.askR .qa5
    (.ask1 .qa5)), (.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), .ask0), ((.askR .qa5
    (.ask1 .qa5)), (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0)]), (6, [((.askR .qa6 (.ask1
    .qa5)), (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0)])]), (16, [(5, [((.askR .qa5 (.ask1
    .qa5)), (.askLL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)))), .ask0)])]), (17,
    [(5, [((.askR .qa5 (.ask1 .qa5)), (.askLL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5)))), .ask0)]), (6, [((.askR .qa6 (.ask1 .qa5)), (.askLL .qa7 (.askR .qa5 (.askLR .qa6
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)))), .ask0)])])]), (5, [(0, [(0, [(.ask0, .ask0, (.askLR
    .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askLR
    .qa5 (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askLR
    .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askLR
    .qa5 (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0, .ask0, (.askR .qa5 (.askL
    .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa5 (.ask1 .qa5) (.askR
    .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askLR .qa5 (.askL .qa5 (.ask1
    .qa5)) (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa5 (.ask1 .qa5)
    (.askRR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa5 (.ask1 .qa5) (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))), (.ask0, .ask0, (.askLR .qa5 (.ask1 .qa6) (.askL .qa6 (.ask1 .qa5)))), (.ask0, .ask0,
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askR .qa5 (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)))]), (5,
    [((.ask1 .qa5), .ask0, (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5),
    .ask0, (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askLR .qa5
    (.askL .qa6 (.ask1 .qa5)) (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0,
    (.askR .qa5 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))))), ((.ask1 .qa5), .ask0, (.askR
    .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa5 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa5 (.askRR .qa6 (.askL .qa5 (.ask1
    .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), .ask0,
    (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa5 (.ask1
    .qa5)))]), (6, [((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa6 (.askL .qa7 (.askR
    .qa5 (.ask1 .qa5)))))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa7 (.askL .qa6
    (.ask1 .qa5))))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1
    .qa5))))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5))))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.askL
    .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.ask1 .qa5),
    (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askL .qa5 (.ask1 .qa5)))])]),
    (6, [(0, [(.ask0, (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa5 (.askR .qa6
    (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6 (.ask1
    .qa5)))), (.ask0, (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.askL .qa5 (.ask1
    .qa5))), (.ask0, (.askL .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0,
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askL .qa6 (.ask1
    .qa5)), (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))),
    (.ask1 .qa5)), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5))]), (5, [((.ask1 .qa5), (.askL .qa6 (.askR .qa6
    (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), ((.ask1 .qa5), (.askL .qa6 (.askR .qa6 (.ask1
    .qa5))), (.ask1 .qa5)), ((.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5)),
    ((.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5))])]), (7, [(0, [(.ask0, (.askL .qa7
    (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa7 (.askR
    .qa5 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa7 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)),
    (.askL .qa5 (.ask1 .qa5)))]), (5, [((.ask1 .qa5), (.askL .qa7 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), (.ask1 .qa5)), ((.ask1 .qa5), (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))),
    (.ask1 .qa5))]), (6, [((.ask1 .qa6), (.askLR .qa7 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)),
    (.ask1 .qa5)), ((.ask1 .qa6), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), (.ask1 .qa5))])]), (15,
    [(0, [(.ask0, (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)))]), (5,
    [((.ask1 .qa5), (.askLL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5))])]), (16,
    [(0, [(.ask0, (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)))]), (5,
    [((.ask1 .qa5), (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), ((.askR
    .qa5 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5))]), (6, [((.askR .qa6
    (.ask1 .qa5)), (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)))])])]), (6,
    [(0, [(0, [(.ask0, .ask0, (.askLR .qa6 (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))
    (.ask1 .qa5))), (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6
    (.ask1 .qa5)))))), (.ask0, .ask0, (.askLR .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR
    .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa7 (.askR
    .qa5 (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR
    .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1
    .qa5))), (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa6))))),
    (.ask0, .ask0, (.askLR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)))),
    (.ask0, .ask0, (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))))),
    (.ask0, .ask0, (.askLR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5))), (.ask0,
    .ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), (.ask0, .ask0,
    (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa6
    (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))), (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5) (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1
    .qa5))), (.ask0, .ask0, (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1
    .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))))), (.ask0, .ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.ask0, .ask0,
    (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.askR .qa6
    (.ask1 .qa5)) (.ask1 .qa5))), (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))]), (5, [((.ask1 .qa5), .ask0,
    (.askLR .qa6 (.ask1 .qa5) (.askRR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))))), ((.ask1 .qa5),
    .ask0, (.askR .qa6 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))))), ((.ask1 .qa5), .ask0,
    (.askR .qa6 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))),
    ((.ask1 .qa5), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))),
    ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))), ((.ask1 .qa5),
    .ask0, (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5))))), ((.askR .qa5 (.ask1 .qa5)), .ask0,
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL
    .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askR .qa5 (.ask1 .qa5)), .ask0, (.askR
    .qa6 (.ask1 .qa5))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))]), (6,
    [((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))),
    ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))))), ((.askL
    .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), ((.askR .qa6
    (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askR .qa6 (.ask1 .qa5)),
    .ask0, (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6
    (.askR .qa6 (.ask1 .qa5)))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa6 (.ask1
    .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5)))]), (7, [((.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askR .qa7 (.askL .qa5 (.ask1 .qa5))), .ask0,
    (.askR .qa6 (.ask1 .qa5))), ((.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1
    .qa5)))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.askLR .qa6 (.askLL .qa7 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.ask1 .qa5))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askL .qa7 (.askR
    .qa5 (.ask1 .qa5)))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0,
    (.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askL
    .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1
    .qa5))) (.ask1 .qa5))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1
    .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))), (.ask0,
    (.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askL
    .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa6
    (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askL
    .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa5
    (.ask1 .qa5))))]), (5, [((.ask1 .qa5), (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5))), ((.ask1 .qa5),
    (.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)))]), (7, [((.askR .qa7 (.askL .qa6 (.ask1 .qa5))), (.ask1
    .qa5), (.askR .qa6 (.ask1 .qa5)))]), (25, [((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.ask1
    .qa5), (.askR .qa6 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.askL .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask0,
    (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.ask1
    .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa6
    (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)))])]), (7, [(0,
    [(.ask0, (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5))),
    (.ask0, (.askL .qa7 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)))]), (5, [((.ask1 .qa5), (.askL .qa7 (.askR
    .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)))])]), (15, [(5, [((.ask1 .qa5), (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)))])])]), (7, [(0, [(0, [(.ask0, .ask0,
    (.askLR .qa7 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5))), (.ask0, .ask0,
    (.askLR .qa7 (.ask1 .qa5) (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))))), (.ask0, .ask0,
    (.askLR .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)))), (.ask0, .ask0,
    (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0,
    (.askLR .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))), (.ask0, .ask0, (.askLR .qa7
    (.ask1 .qa5) (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa7 (.askR .qa5
    (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa7 (.askR .qa6 (.ask1 .qa5))
    (.askL .qa5 (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6
    (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa7 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1
    .qa5))))]), (5, [((.ask1 .qa5), .ask0, (.askR .qa7 (.askL .qa5 (.askR .qa7 (.askL .qa5 (.ask1
    .qa5)))))), ((.ask1 .qa5), .ask0, (.askR .qa7 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5)))))), ((.ask1 .qa5), .ask0, (.askR .qa7 (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.ask1
    .qa5)))), ((.ask1 .qa5), .ask0, (.askR .qa7 (.askLR .qa5 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5)))
    (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askR .qa7 (.askL .qa5 (.askR .qa5 (.ask1 .qa5))))),
    ((.ask1 .qa5), .ask0, (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5),
    .ask0, (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)))]), (6, [((.askR .qa6 (.ask1 .qa5)),
    .ask0, (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))))])]), (5, [(0, [(.ask0, (.ask1 .qa5),
    (.askL .qa7 (.askR .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))))), (.ask0, (.ask1 .qa5), (.askL
    .qa7 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))))), (.ask0, (.ask1 .qa5), (.askL .qa7
    (.askLR .qa7 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa7
    (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))))), (.ask0, (.ask1 .qa5),
    (.askL .qa7 (.askR .qa5 (.askL .qa5 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa7 (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askLR .qa7 (.ask1 .qa5) (.askL .qa5
    (.ask1 .qa5))))])]), (6, [(0, [(.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa7 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5)))))])])]), (15, [(5, [(0, [(.ask0, (.askL .qa5 (.ask1 .qa5)), (.askLL .qa5
    (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))))]), (5, [((.ask1 .qa5), (.askL .qa5 (.ask1
    .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))])]), (6, [(0, [(.ask0, (.askL .qa6 (.ask1
    .qa5)), (.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.ask1
    .qa5)), (.askLL .qa5 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))))]), (5, [((.ask1
    .qa5), (.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), ((.ask1
    .qa5), (.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5),
    (.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))])])]), (16, [(5, [(0,
    [(.ask0, (.askL .qa5 (.ask1 .qa5)), (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))))])]), (6, [(5, [((.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa6
    (.ask1 .qa5)))), ((.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa5 (.ask1
    .qa5))))])])]), (17, [(5, [(0, [(.ask0, (.askL .qa5 (.ask1 .qa5)), (.askLL .qa7 (.askLR .qa5
    (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))))])])]), (25, [(0, [(5, [((.askR .qa5 (.ask1 .qa5)),
    .ask0, (.askRR .qa5 (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))))]), (6, [((.askR .qa6
    (.ask1 .qa5)), .ask0, (.askRR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), ((.askR .qa6
    (.ask1 .qa5)), .ask0, (.askRR .qa5 (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))))])]),
    (5, [(5, [((.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))]),
    (6, [((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askRR .qa5 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))), ((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))),
    ((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))])])]), (26,
    [(0, [(5, [((.askR .qa5 (.ask1 .qa5)), .ask0, (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5))))])]), (5, [(6, [((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askRR .qa6
    (.askL .qa6 (.ask1 .qa5)))), ((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5))))])])]), (27, [(0, [(5, [((.askR .qa5 (.ask1 .qa5)), .ask0, (.askRR .qa7 (.askLR
    .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 23 of the quiz tree: `bucketize (chainList leaves23)`. -/
def bleaves23 : QuizBuckets :=
  [(0, [(5, [(5, [((.askR .qa5 (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6))), (.askL .qa5
    (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)),
    .ask0), ((.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5)),
    .ask0), ((.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (6,
    [((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askR
    .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (25, [((.askRR .qa5 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askRR .qa5 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5)), .ask0)])]), (6, [(5, [((.askR .qa5 (.askLR .qa7
    (.ask1 .qa6) (.ask1 .qa5))), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0), ((.askR .qa5
    (.askLR .qa6 (.ask1 .qa6) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))), (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)),
    .ask0), ((.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)),
    .ask0), ((.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0)]), (6,
    [((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0)]), (7, [((.askLR
    .qa7 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0)])]), (8, [(5,
    [((.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askLR .qa8 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)),
    .ask0)])])]), (5, [(0, [(0, [(.ask0, .ask0, (.askLR .qa5 (.askL .qa7 (.askL .qa6 (.ask1 .qa5)))
    (.askL .qa5 (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askR .qa7
    (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa5 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5
    (.ask1 .qa6))) (.ask1 .qa6))), (.ask0, .ask0, (.askLR .qa5 (.askL .qa6 (.askL .qa6 (.askR .qa6
    (.ask1 .qa5)))) (.ask1 .qa5))), (.ask0, .ask0, (.askLR .qa5 (.askL .qa6 (.askR .qa6 (.ask1
    .qa5))) (.ask1 .qa5))), (.ask0, .ask0, (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1
    .qa5)))), (.ask0, .ask0, (.askLR .qa5 (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))
    (.askL .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askL .qa5 (.askLR .qa6 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa5 (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))) (.ask1 .qa5))), (.ask0, .ask0, (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6
    (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1
    .qa5)))), (.ask0, .ask0, (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.ask0, .ask0,
    (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)))]), (5, [((.ask1 .qa5), .ask0, (.askLR .qa5
    (.askR .qa6 (.ask1 .qa5)) (.askR .qa7 (.askL .qa6 (.ask1 .qa5))))), ((.askR .qa5 (.askR .qa7
    (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.askR .qa5 (.ask1
    .qa5)), .ask0, (.askR .qa5 (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))))), ((.ask1 .qa5),
    .ask0, (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa7 (.ask1 .qa5)))), ((.ask1 .qa5), .ask0,
    (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5)))), ((.ask1 .qa5), .ask0,
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.ask1 .qa5))))), ((.askR .qa5 (.ask1 .qa5)),
    .ask0, (.askR .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askLR .qa5
    (.ask1 .qa6) (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), ((.askR .qa5 (.ask1 .qa5)), .ask0, (.askR
    .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), ((.askR .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askLR .qa5 (.ask1 .qa5) (.askR
    .qa7 (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askLR .qa5 (.ask1 .qa5) (.askL .qa7
    (.askR .qa5 (.ask1 .qa5))))), ((.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6))), .ask0,
    (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), ((.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))),
    .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0,
    (.askR .qa5 (.ask1 .qa5))), ((.askR .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa6))), ((.ask1 .qa5), .ask0, (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6)))), ((.ask1
    .qa5), .ask0, (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0,
    (.askLR .qa5 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))), ((.askR .qa5 (.askR .qa6
    (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.ask1 .qa5), .ask0, (.askLR .qa5 (.ask1
    .qa5) (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askLR .qa5 (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))),
    ((.askR .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), ((.askR .qa5 (.ask1
    .qa5)), .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askLR .qa5
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5))), ((.ask1 .qa5), .ask0, (.askLR .qa5
    (.ask1 .qa5) (.ask1 .qa5))), ((.askR .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5)))]),
    (6, [((.askR .qa6 (.ask1 .qa5)), .ask0, (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5))))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa7 (.askL
    .qa5 (.ask1 .qa5))))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askLR .qa5 (.askR .qa6 (.ask1 .qa5))
    (.ask1 .qa6))), ((.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askL .qa5 (.askR .qa6 (.ask1
    .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))))), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askR
    .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), ((.askR .qa6 (.ask1 .qa5)),
    .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0,
    (.askL .qa5 (.ask1 .qa5))), ((.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askLR .qa5 (.ask1
    .qa5) (.ask1 .qa5))), ((.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askL .qa5 (.ask1
    .qa5))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5)))]), (7, [((.askR .qa7
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.ask1
    .qa5), (.askL .qa5 (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))))), (.ask0, (.ask1 .qa5),
    (.askL .qa5 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))))), (.ask0, (.ask1 .qa5), (.askL
    .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askL .qa5 (.askL .qa5
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.ask0, (.ask1 .qa5), (.askL .qa5 (.askL .qa5 (.askL
    .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.ask0, (.ask1 .qa5), (.askL .qa5 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))),
    (.ask0, (.ask1 .qa5), (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askL .qa5
    (.askL .qa5 (.ask1 .qa5))))]), (5, [((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5),
    (.ask1 .qa5)), ((.ask1 .qa5), (.ask1 .qa5), (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.ask1
    .qa5), (.ask1 .qa5), (.askL .qa5 (.ask1 .qa5))), ((.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5),
    (.ask1 .qa5))]), (6, [((.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5), (.ask1
    .qa5)), ((.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5), (.ask1 .qa5)), ((.askR .qa6
    (.ask1 .qa5)), (.ask1 .qa5), (.ask1 .qa5))]), (7, [((.askR .qa7 (.askR .qa6 (.ask1 .qa5))),
    (.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5))]), (25, [((.askRR .qa5 (.askL .qa6 (.ask1 .qa5))),
    (.ask1 .qa5), (.askL .qa5 (.ask1 .qa5))), ((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.ask1
    .qa5), (.askL .qa5 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5
    (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))))), (.ask0, (.askL .qa6 (.askR .qa7 (.askL
    .qa5 (.ask1 .qa5)))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1
    .qa5)), (.askL .qa5 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5)))), (.ask0, (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.askR
    .qa6 (.ask1 .qa5))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1 .qa5)),
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))]), (5,
    [((.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6)), (.ask1 .qa6), (.ask1 .qa5)), ((.ask1
    .qa5), (.askR .qa6 (.ask1 .qa6)), (.askL .qa5 (.ask1 .qa5))), ((.askR .qa5 (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5)), ((.askR .qa5 (.ask1 .qa5)),
    (.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5)), ((.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)), (.askL .qa5
    (.ask1 .qa5))), ((.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5))), ((.askR
    .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5))]), (6, [((.askL .qa6 (.ask1 .qa5)),
    (.ask1 .qa6), (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.askR .qa6 (.ask1 .qa5)), (.askR .qa6
    (.ask1 .qa5)), (.ask1 .qa5)), ((.askL .qa6 (.ask1 .qa5)), (.ask1 .qa6), (.askL .qa5 (.ask1
    .qa5)))])]), (7, [(0, [(.ask0, (.askL .qa7 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askL .qa5
    (.ask1 .qa5)))), (.ask0, (.askL .qa7 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))), (.ask0, (.askR .qa7 (.askL .qa5 (.ask1 .qa5))), (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))), (.ask0, (.askL .qa7 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))))]), (5, [((.ask1 .qa5), (.askLR .qa7 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)), (.askL
    .qa5 (.askL .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa6)), (.askL
    .qa5 (.ask1 .qa5))), ((.ask1 .qa5), (.askL .qa7 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1
    .qa5))), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa7 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)),
    ((.askR .qa5 (.ask1 .qa5)), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), (.ask1 .qa5)), ((.ask1
    .qa5), (.askL .qa7 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), ((.ask1 .qa5), (.askR
    .qa7 (.askL .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.ask1 .qa5)),
    (.askL .qa7 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)),
    (.askL .qa7 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5))), ((.ask1 .qa6), (.askR .qa7 (.askL .qa5
    (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)))])])]), (6, [(0, [(0, [(.ask0, .ask0, (.askLR .qa6
    (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa6
    (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))), (.ask0, .ask0, (.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.askL .qa5 (.askR .qa5
    (.ask1 .qa5))) (.ask1 .qa5))), (.ask0, .ask0, (.askLR .qa6 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))) (.ask1 .qa5)))]), (5, [((.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), .ask0,
    (.askR .qa6 (.ask1 .qa5))), ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6
    (.ask1 .qa5)))), ((.askR .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))))), ((.ask1 .qa5), .ask0, (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5)))))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5))), ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askR
    .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)),
    .ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), ((.ask1 .qa5), .ask0, (.askLR .qa6 (.askR .qa5
    (.ask1 .qa5)) (.ask1 .qa5))), ((.askR .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5)))]),
    (6, [((.askL .qa6 (.ask1 .qa5)), .ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), ((.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askR .qa6 (.ask1 .qa5)),
    .ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))]), (25, [((.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))), ((.askRR .qa5 (.askL .qa5
    (.ask1 .qa5))), .ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.ask1
    .qa5), (.askL .qa6 (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))))), (.ask0, (.ask1 .qa5),
    (.askL .qa6 (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.ask0, (.ask1 .qa5), (.askL
    .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa6
    (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1
    .qa5))))), (.ask0, (.ask1 .qa5), (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))), (.ask0,
    (.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askL
    .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))))]), (5, [((.ask1 .qa5), (.ask1 .qa5), (.askL .qa6
    (.askR .qa5 (.ask1 .qa5))))]), (6, [((.ask1 .qa6), (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askR
    .qa6 (.askL .qa5 (.ask1 .qa5))))), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5), (.askR
    .qa6 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)))]),
    (26, [((.askRR .qa6 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa6 (.askR .qa5 (.ask1
    .qa5))))])]), (6, [(0, [(.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))))), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))),
    (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))]), (5, [((.ask1
    .qa5), (.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), (.askL
    .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR .qa5 (.ask1 .qa5))))])])]), (7, [(0, [(0, [(.ask0, .ask0,
    (.askLR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa6
    (.ask1 .qa6)))), (.ask0, .ask0, (.askLR .qa7 (.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))
    (.ask1 .qa5))), (.ask0, .ask0, (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1
    .qa5))))]), (5, [((.ask1 .qa5), .ask0, (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1
    .qa5))))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.askL .qa7 (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5)) (.ask1 .qa5)))), (.ask0, (.askL .qa5 (.ask1 .qa5)), (.askL .qa7 (.askLR .qa5
    (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))))), (.ask0, (.askL .qa5 (.ask1 .qa5)), (.askL .qa7
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))))]), (6, [((.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5),
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))])])]), (15, [(5, [(5, [((.askR .qa5 (.ask1 .qa5)),
    (.askL .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))])]), (6, [(5, [((.ask1
    .qa5), (.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1
    .qa5)))), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))))])])]), (16, [(6, [(5, [((.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)), (.askLL .qa6 (.askLR
    .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 24 of the quiz tree: `bucketize (chainList leaves24)`. -/
def bleaves24 : QuizBuckets :=
  [(0, [(15, [(5, [((.ask1 .qa5), (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))),
    .ask0)])])]), (5, [(0, [(0, [(.ask0, .ask0, (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1
    .qa5))))), (.ask0, .ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 25 of the quiz tree: `bucketize (chainList leaves25)`. -/
def bleaves25 : QuizBuckets :=
  [(0, [(5, [(5, [((.ask1 .qa5), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.ask1 .qa5),
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askL .qa5
    (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa6))), .ask0), ((.askL .qa6 (.ask1
    .qa5)), (.askL .qa5 (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))), .ask0),
    ((.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0), ((.askL
    .qa6 (.ask1 .qa5)), (.askL .qa5 (.askLL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0), ((.askL .qa6
    (.ask1 .qa5)), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askL .qa6 (.ask1 .qa5)),
    (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askL
    .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)])]), (6, [(5, [((.ask1 .qa5), (.askLR .qa6 (.askLL .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5)), .ask0), ((.ask1 .qa5),
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))), .ask0)]), (6, [((.ask1 .qa6), (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)),
    .ask0)])]), (15, [(5, [((.ask1 .qa5), (.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))),
    .ask0)]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))),
    .ask0)])]), (16, [(5, [((.ask1 .qa5), (.askLL .qa6 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL
    .qa6 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askLL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5))
    (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askLL .qa6 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5))
    (.ask1 .qa5))), .ask0)])])]), (6, [(0, [(0, [(.ask0, .ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))))), (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5)))), (.ask0, .ask0, (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), (.ask0, .ask0,
    (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5)
    (.askR .qa5 (.ask1 .qa5))))]), (5, [((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))])]), (5, [(0, [(.ask0,
    (.ask1 .qa5), (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5))), (.ask0, (.askR
    .qa5 (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5)))])]), (15, [(5, [((.ask1 .qa5), (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)))])])]), (25, [(0, [(5, [((.ask1 .qa5),
    .ask0, (.askRR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askRR .qa5
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))])]), (5, [(5, [((.ask1 .qa5), (.askL .qa5 (.ask1
    .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askL .qa5
    (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))])]), (6, [(5, [((.ask1 .qa5), (.askL
    .qa6 (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))])])]), (26, [(0, [(5, [((.ask1
    .qa5), .ask0, (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))),
    ((.ask1 .qa5), .ask0, (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))))),
    ((.ask1 .qa5), .ask0, (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))))])])])]

/-- The buckets of leaf list 27 of the quiz tree: `bucketize (chainList leaves27)`. -/
def bleaves27 : QuizBuckets :=
  [(0, [(5, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5
    (.ask1 .qa6)))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))),
    .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))),
    .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)]), (6,
    [((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa6))),
    .ask0), ((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.askLR .qa6 (.askLL .qa5 (.askR
    .qa5 (.ask1 .qa5))) (.ask1 .qa6))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa6
    (.ask1 .qa5))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1
    .qa5)))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)]),
    (8, [((.askLR .qa8 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))), (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))), .ask0)])]), (6, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0)]),
    (6, [((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0)])]), (7, [(6,
    [((.askR .qa6 (.ask1 .qa5)), (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0)])]),
    (15, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))),
    .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))),
    .ask0)])])]), (6, [(0, [(0, [(.ask0, .ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5
    (.askL .qa6 (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askL .qa6
    (.ask1 .qa5))))), (.ask0, .ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1
    .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askL .qa5 (.ask1 .qa5))))),
    (.ask0, .ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))]), (5,
    [((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))))),
    ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))))), ((.ask1
    .qa5), .ask0, (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR
    .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa5
    (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1
    .qa5)))), ((.askR .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), ((.ask1
    .qa5), .ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))]), (6, [((.askR .qa6 (.ask1
    .qa5)), .ask0, (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))), ((.askL .qa6 (.askL .qa5
    (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5))))])]), (5, [(0, [(.ask0, (.askL .qa5 (.askL .qa7 (.askR .qa5
    (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askL .qa5 (.askL .qa6 (.ask1 .qa5))),
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askLR .qa6 (.askL .qa6 (.ask1
    .qa5)) (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5)))))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLR .qa6 (.askL .qa6 (.ask1
    .qa5)) (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.askR .qa6
    (.ask1 .qa5)))), (.ask0, (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))),
    (.ask0, (.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5
    (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.ask0, (.ask1 .qa5), (.askLR .qa6
    (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1
    .qa5)))]), (5, [((.ask1 .qa5), (.ask1 .qa5), (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))]), (6,
    [((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askR .qa6
    (.ask1 .qa5)), (.ask1 .qa5), (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))])]), (6, [(0, [(.ask0,
    (.askR .qa6 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.ask0, (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)))]), (5, [((.askL .qa5 (.ask1 .qa5)), (.ask1 .qa6), (.askR .qa6 (.askL
    .qa6 (.askR .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL
    .qa6 (.ask1 .qa5))), ((.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5)))])]),
    (15, [(0, [(.ask0, (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askLR .qa6 (.askL .qa6 (.ask1
    .qa5)) (.ask1 .qa5))), (.ask0, (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)))])]), (16, [(5, [((.ask1 .qa5), (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))),
    (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))])])]), (7, [(0, [(0, [(.ask0, .ask0, (.askLR .qa7 (.askR
    .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5)))), (.ask0,
    .ask0, (.askLR .qa7 (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))), (.ask0,
    .ask0, (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))]), (5, [((.ask1 .qa5),
    .ask0, (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))))), ((.askR
    .qa5 (.ask1 .qa5)), .ask0, (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))),
    ((.askR .qa5 (.ask1 .qa5)), .ask0, (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))))])]),
    (5, [(0, [(.ask0, (.ask1 .qa5), (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1
    .qa5))))])]), (6, [(5, [((.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)), (.askR .qa7 (.askL .qa5 (.ask1
    .qa5))))])])]), (25, [(5, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), (.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5))))]), (6, [((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askRR .qa5
    (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6))))), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5
    (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))])])]), (26, [(5, [(6, [((.askR .qa6
    (.ask1 .qa5)), (.ask1 .qa5), (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))))])])])]

/-- The buckets of leaf list 28 of the quiz tree: `bucketize (chainList leaves28)`. -/
def bleaves28 : QuizBuckets :=
  [(5, [(0, [(0, [(.ask0, .ask0, (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)))),
    (.ask0, .ask0, (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))]), (5,
    [((.ask1 .qa5), .ask0, (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))),
    ((.ask1 .qa5), .ask0, (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))), ((.askR .qa5 (.ask1
    .qa5)), .ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))]), (6, [((.askLR .qa6 (.askL .qa5 (.ask1
    .qa5)) (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askR .qa6 (.ask1 .qa5)), .ask0,
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.askL .qa5 (.askLR
    .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))))]), (5, [((.ask1 .qa5), (.askL .qa5 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)))]), (6,
    [((.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa6)))), ((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))),
    ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5))])]), (6, [(0, [(.ask0,
    (.askR .qa6 (.ask1 .qa5)), (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))]), (5, [((.ask1
    .qa5), (.askR .qa6 (.ask1 .qa6)), (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))), ((.ask1
    .qa5), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), ((.askR .qa5 (.ask1
    .qa5)), (.askR .qa6 (.ask1 .qa5)), (.askR .qa5 (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 29 of the quiz tree: `bucketize (chainList leaves29)`. -/
def bleaves29 : QuizBuckets :=
  [(0, [(5, [(0, [(.ask0, (.ask1 .qa5), .ask0)])])]), (5, [(25, [(0, [(.ask0, (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5))), (.ask1 .qa5))])])])]

/-- The buckets of leaf list 30 of the quiz tree: `bucketize (chainList leaves30)`. -/
def bleaves30 : QuizBuckets :=
  [(0, [(0, [(5, [((.ask1 .qa5), .ask0, .ask0)]), (6, [((.askL .qa6 (.askR .qa6 (.askLL .qa6 (.askR
    .qa6 (.ask1 .qa5))))), .ask0, .ask0), ((.askR .qa6 (.askL .qa6 (.askRR .qa6 (.askL .qa6 (.ask1
    .qa5))))), .ask0, .ask0), ((.askL .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))),
    .ask0, .ask0), ((.askR .qa6 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0, .ask0),
    ((.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0, .ask0), ((.askR .qa6 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5)))), .ask0, .ask0), ((.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))), .ask0, .ask0), ((.askL .qa6 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))),
    .ask0, .ask0), ((.askR .qa6 (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))), .ask0,
    .ask0), ((.askL .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0, .ask0), ((.askR .qa6
    (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0, .ask0), ((.askL .qa6 (.askR .qa6 (.ask1
    .qa5))), .ask0, .ask0), ((.askR .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askL .qa6
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, .ask0)])]), (5, [(6, [((.askR .qa6 (.askLL .qa6
    (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0)]), (26, [((.askRR .qa6 (.askL .qa5 (.ask1
    .qa5))), (.ask1 .qa5), .ask0)])])]), (5, [(0, [(6, [((.askL .qa6 (.askRR .qa6 (.askL .qa6 (.ask1
    .qa5)))), .ask0, (.ask1 .qa5))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.ask1 .qa5))])]), (25, [(0,
    [(.ask0, (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5))])]), (26, [(0, [(.ask0, (.askRR
    .qa6 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5))])])]), (6, [(5, [(0, [(.ask0, (.ask1 .qa5),
    (.askR .qa6 (.ask1 .qa6))), (.ask0, (.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)))])])]), (15, [(5,
    [(0, [(.ask0, (.ask1 .qa5), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))])])]), (16, [(5, [(0,
    [(.ask0, (.ask1 .qa5), (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 32 of the quiz tree: `bucketize (chainList leaves32)`. -/
def bleaves32 : QuizBuckets :=
  [(0, [(0, [(6, [((.askR .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0, .ask0),
    ((.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)), .ask0, .ask0), ((.askR .qa6
    (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), .ask0, .ask0), ((.askR .qa6 (.askL .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0, .ask0), ((.askR .qa6 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5)))), .ask0, .ask0), ((.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0,
    .ask0), ((.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), .ask0, .ask0), ((.askR .qa6 (.askL
    .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5)), .ask0, .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))), .ask0, .ask0),
    ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)), .ask0, .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), .ask0, .ask0)])]), (5, [(6,
    [((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), .ask0)]), (25, [((.askRR .qa5 (.askR .qa6 (.askL .qa6
    (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askRR .qa5 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5),
    .ask0), ((.askRR .qa5 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5), .ask0)]), (26, [((.askRR .qa6
    (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))), (.ask1 .qa5), .ask0)])]), (6, [(6,
    [((.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1
    .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0)])])]), (5, [(0, [(6, [((.askR .qa6 (.askL .qa6 (.askRR
    .qa6 (.askL .qa5 (.ask1 .qa5))))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askR .qa6 (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0,
    (.ask1 .qa5)), ((.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5))]),
    (16, [((.askLL .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askL .qa5 (.ask1 .qa5)))])]), (5, [(0,
    [(.ask0, (.ask1 .qa5), (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.ask1
    .qa5), (.askL .qa5 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1
    .qa5)))])]), (25, [(0, [(.ask0, (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1
    .qa5)))])]), (26, [(0, [(.ask0, (.askRR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), (.askL
    .qa5 (.ask1 .qa5))), (.ask0, (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1
    .qa5)))])])]), (6, [(0, [(0, [(.ask0, .ask0, (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6)))
    (.askR .qa6 (.ask1 .qa5)))), (.ask0, .ask0, (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6)))
    (.askR .qa5 (.ask1 .qa5))))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.askL .qa6 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1
    .qa5))) (.ask1 .qa5))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0,
    (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.ask1 .qa6), (.askLR .qa6
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))])])]), (15, [(6, [(0, [(.ask0, (.askL .qa6 (.ask1
    .qa5)), (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))))])])]), (16, [(5, [(0, [(.ask0, (.ask1 .qa5),
    (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))))])]), (6, [(0, [(.ask0,
    (.askL .qa6 (.ask1 .qa5)), (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))))])])])]

/-- The buckets of leaf list 33 of the quiz tree: `bucketize (chainList leaves33)`. -/
def bleaves33 : QuizBuckets :=
  [(0, [(0, [(6, [((.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), .ask0, .ask0),
    ((.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askR .qa6 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))), .ask0, .ask0), ((.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1
    .qa5))), .ask0, .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))), .ask0,
    .ask0)])]), (5, [(6, [((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askR
    .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5), .ask0)]), (25, [((.askRR .qa5 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askRR .qa5 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))), (.ask1 .qa5), .ask0)]), (26, [((.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5))
    (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askRR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askRR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0)])])]), (5, [(0, [(6, [((.askLR .qa6 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)), .ask0, (.ask1 .qa5)), ((.askR .qa6 (.ask1 .qa5)),
    .ask0, (.askR .qa5 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.askL .qa5 (.askL .qa6
    (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))]), (25, [((.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa5 (.ask1 .qa5)))])]), (6, [(0, [(.ask0,
    (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))
    (.ask1 .qa6)))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askLL .qa6 (.askLR .qa5 (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa5)))))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa6
    (.askR .qa6 (.ask1 .qa5))))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askLL .qa5 (.askL
    .qa6 (.ask1 .qa5))))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1
    .qa5))))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))]), (25,
    [((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1
    .qa5)))])])]), (6, [(5, [(0, [(.ask0, (.ask1 .qa5), (.askLR .qa6 (.askLL .qa6 (.askLR .qa5
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5))), (.ask0, (.ask1 .qa5), (.askL .qa6
    (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))]),
    (25, [((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)))])]),
    (6, [(0, [(.ask0, (.ask1 .qa6), (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)))])])]),
    (15, [(5, [(0, [(.ask0, (.ask1 .qa5), (.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))))]),
    (6, [((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))])]), (6,
    [(0, [(.ask0, (.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))))])])]), (16, [(5, [(0, [(.ask0, (.ask1 .qa5), (.askLL .qa6 (.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askLL .qa6 (.askLR .qa5
    (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askLL .qa6 (.askLR .qa5
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 34 of the quiz tree: `bucketize (chainList leaves34)`. -/
def bleaves34 : QuizBuckets :=
  [(0, [(5, [(0, [(.ask0, (.ask1 .qa5), .ask0)])]), (6, [(0, [(.ask0, (.askL .qa6 (.askR .qa6
    (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0), (.ask0, (.askR .qa6 (.askL .qa6 (.askRR .qa6
    (.askL .qa6 (.ask1 .qa5))))), .ask0), (.ask0, (.askL .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))))), .ask0), (.ask0, (.askR .qa6 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))))), .ask0), (.ask0, (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0), (.ask0,
    (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0), (.ask0, (.askL .qa6 (.askR .qa6
    (.askL .qa6 (.ask1 .qa5)))), .ask0), (.ask0, (.askL .qa6 (.askR .qa6 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))))), .ask0), (.ask0, (.askR .qa6 (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))))), .ask0), (.ask0, (.askL .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0), (.ask0,
    (.askR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0), (.ask0, (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))), .ask0), (.ask0, (.askR .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askL
    .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0)]), (5, [((.ask1 .qa5), (.askL .qa6 (.askRR
    .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0)])])]), (5, [(0, [(5, [((.ask1 .qa5), .ask0, (.ask1
    .qa5))]), (6, [((.askR .qa6 (.ask1 .qa6)), .ask0, (.ask1 .qa5)), ((.askR .qa6 (.ask1 .qa5)),
    .ask0, (.ask1 .qa5))]), (15, [((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), .ask0, (.ask1 .qa5))]),
    (16, [((.askLL .qa6 (.askR .qa5 (.ask1 .qa5))), .ask0, (.ask1 .qa5))])]), (6, [(0, [(.ask0,
    (.askR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5))])]), (26, [(0, [(.ask0,
    (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5))])])]), (25, [(0, [(5, [((.ask1 .qa5),
    .ask0, (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))])])]), (26, [(0, [(5, [((.ask1 .qa5), .ask0,
    (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 35 of the quiz tree: `bucketize (chainList leaves35)`. -/
def bleaves35 : QuizBuckets :=
  [(0, [(5, [(5, [((.ask1 .qa5), (.ask1 .qa5), .ask0)])]), (6, [(5, [((.ask1 .qa5), (.askR .qa6
    (.askR .qa6 (.ask1 .qa6))), .ask0), ((.ask1 .qa5), (.askR .qa6 (.askR .qa6 (.ask1 .qa5))),
    .ask0), ((.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)), .ask0)])])]), (5, [(0, [(5, [((.ask1 .qa5),
    .ask0, (.ask1 .qa5))]), (6, [((.askR .qa6 (.askR .qa6 (.ask1 .qa6))), .ask0, (.ask1 .qa5)),
    ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askR .qa6 (.ask1 .qa5)),
    .ask0, (.ask1 .qa5))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.ask1 .qa5))])])]), (6, [(5, [(0,
    [(.ask0, (.ask1 .qa5), (.askR .qa6 (.askR .qa6 (.ask1 .qa6)))), (.ask0, (.ask1 .qa5), (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 37 of the quiz tree: `bucketize (chainList leaves37)`. -/
def bleaves37 : QuizBuckets :=
  [(0, [(0, [(6, [((.askLR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5)))), .ask0, .ask0)])]), (5, [(5, [((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.ask1
    .qa5), .ask0), ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askR .qa5
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.ask1 .qa5)),
    (.ask1 .qa5), .ask0)]), (6, [((.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5),
    .ask0), ((.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askL .qa6 (.ask1
    .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5), .ask0),
    ((.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0),
    ((.askR .qa6 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.ask1 .qa5)),
    (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5),
    .ask0)]), (25, [((.askRR .qa5 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0)]),
    (26, [((.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0),
    ((.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.ask1 .qa5), .ask0)])]),
    (6, [(5, [((.askR .qa5 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))), .ask0), ((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askR .qa6 (.askR .qa6 (.ask1 .qa6))), .ask0),
    ((.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.askR .qa6 (.ask1 .qa5))),
    .ask0), ((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5
    (.ask1 .qa5)), (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.ask1 .qa5)),
    (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5)),
    .ask0)]), (6, [((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))),
    .ask0), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6
    (.askR .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askLR .qa6 (.ask1 .qa5)
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1
    .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0)]), (25, [((.askRR .qa5 (.askR .qa6 (.ask1 .qa5))),
    (.askL .qa6 (.ask1 .qa5)), .ask0)])])]), (5, [(5, [(0, [(.ask0, (.ask1 .qa5), (.askL .qa5 (.askR
    .qa6 (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), (.ask0,
    (.ask1 .qa5), (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5),
    (.askL .qa5 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL
    .qa5 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))),
    (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.askL .qa6 (.ask1 .qa6))), (.askL
    .qa5 (.ask1 .qa5))), (.ask0, (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askR .qa6 (.ask1
    .qa5)))), (.ask0, (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0,
    (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL
    .qa5 (.ask1 .qa5)))]), (25, [((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1
    .qa5)), (.ask1 .qa5))])])]), (6, [(0, [(0, [(.ask0, .ask0, (.askLR .qa6 (.askLL .qa6 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))])]), (5, [(0, [(.ask0, (.ask1 .qa5),
    (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6
    (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))),
    (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askL .qa6
    (.askR .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5))),
    (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))])]), (6, [(0, [(.ask0, (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1
    .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa6
    (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askLR .qa6 (.askLL .qa5 (.askR
    .qa5 (.ask1 .qa5))) (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.ask1
    .qa5)))])])]), (15, [(5, [(0, [(.ask0, (.ask1 .qa5), (.askLL .qa5 (.askL .qa6 (.askR .qa5 (.ask1
    .qa5))))), (.ask0, (.ask1 .qa5), (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))))])]), (6, [(0, [(.ask0,
    (.askR .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))))]), (5, [((.ask1 .qa5),
    (.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))])])]), (16, [(5, [(0,
    [(.ask0, (.ask1 .qa5), (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))))])])])]

/-- The buckets of leaf list 39 of the quiz tree: `bucketize (chainList leaves39)`. -/
def bleaves39 : QuizBuckets :=
  [(0, [(5, [(5, [((.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0),
    ((.askR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askLR .qa5
    (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.ask1
    .qa5), .ask0)]), (6, [((.askR .qa6 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1
    .qa5))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5))))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.ask1
    .qa5), .ask0), ((.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0),
    ((.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askLR .qa6
    (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa5 (.ask1
    .qa5))), (.askR .qa5 (.ask1 .qa5)), .ask0)])]), (6, [(5, [((.askR .qa5 (.askR .qa5 (.ask1
    .qa5))), (.askR .qa6 (.askR .qa6 (.ask1 .qa6))), .ask0), ((.askR .qa5 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa5 (.ask1 .qa5))),
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6
    (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)),
    .ask0), ((.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), .ask0)]), (6,
    [((.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0),
    ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askR .qa5
    (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))),
    (.askR .qa6 (.ask1 .qa5)), .ask0)])])]), (5, [(5, [(0, [(.ask0, (.ask1 .qa5), (.askL .qa5 (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa5 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))),
    (.ask0, (.ask1 .qa5), (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.ask1
    .qa5), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))])]), (6, [(0, [(.ask0, (.askL .qa6 (.askL .qa6
    (.ask1 .qa6))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1 .qa5)),
    (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa5
    (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))])])]), (6,
    [(5, [(0, [(.ask0, (.ask1 .qa5), (.askL .qa6 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6
    (.ask1 .qa5)))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5))
    (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))))), (.ask0, (.ask1 .qa5), (.askL .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0,
    (.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askL
    .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5))), (.ask0, (.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))))])]), (6, [(0, [(.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))))), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0,
    (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.ask1
    .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))])])]), (15, [(5, [(0, [(.ask0, (.ask1 .qa5),
    (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))))])])])]

/-- The buckets of leaf list 41 of the quiz tree: `bucketize (chainList leaves41)`. -/
def bleaves41 : QuizBuckets :=
  [(0, [(5, [(0, [(.ask0, (.askL .qa5 (.askL .qa6 (.askL .qa6 (.askL .qa6 (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5))))))), .ask0), (.ask0, (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5)),
    .ask0), (.ask0, (.askL .qa5 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))), .ask0),
    (.ask0, (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askL .qa5 (.askLL .qa5 (.askR
    .qa5 (.ask1 .qa5)))), .ask0), (.ask0, (.askL .qa5 (.ask1 .qa5)), .ask0)])]), (6, [(0, [(.ask0,
    (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))), .ask0), (.ask0, (.askL .qa6
    (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0), (.ask0, (.askL .qa6 (.askR .qa6
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), .ask0), (.ask0, (.askL .qa6 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5)))), .ask0), (.ask0, (.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0),
    (.ask0, (.askL .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa6 (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5)), .ask0), (.ask0, (.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0)]), (5, [((.ask1 .qa5),
    (.askL .qa6 (.ask1 .qa5)), .ask0)]), (6, [((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0)])]), (15,
    [(5, [((.ask1 .qa5), (.askLL .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0), ((.ask1
    .qa5), (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askLL .qa5 (.askL .qa5
    (.ask1 .qa5))), .ask0)])]), (16, [(5, [((.ask1 .qa5), (.askLL .qa6 (.askR .qa5 (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))))), .ask0)])])]), (5, [(0, [(5, [((.ask1 .qa5), .ask0, (.askR .qa5
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa5 (.ask1 .qa5)))]),
    (6, [((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa6)))), ((.askR .qa6
    (.ask1 .qa5)), .ask0, (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))), ((.askR .qa6 (.ask1
    .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5)))]), (15, [((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))),
    .ask0, (.askR .qa5 (.ask1 .qa5)))]), (16, [((.askLL .qa6 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askLL .qa6 (.askR .qa5 (.ask1 .qa5))), .ask0,
    (.askR .qa5 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.ask1 .qa5))])]), (6, [(0,
    [(.ask0, (.askL .qa6 (.askR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))))), (.ask1 .qa5)),
    (.ask0, (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askL .qa6
    (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))), (.ask1 .qa5)), (.ask0, (.askR .qa6
    (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askLL .qa5 (.askR
    .qa5 (.ask1 .qa5)))), (.ask1 .qa5))])]), (26, [(0, [(.ask0, (.askRR .qa6 (.askL .qa6 (.ask1
    .qa5))), (.askR .qa5 (.ask1 .qa5)))])])]), (6, [(0, [(0, [(.ask0, .ask0, (.askLR .qa6 (.askL
    .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa6))))), (.ask0, .ask0, (.askLR .qa6 (.askL
    .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))))]), (5, [((.ask1 .qa5), .ask0, (.askR
    .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askLR .qa6 (.ask1 .qa5)
    (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), ((.ask1 .qa5), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.ask1 .qa5)))]), (6, [((.ask1 .qa6), .ask0,
    (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))])]), (5, [(0, [(.ask0, (.ask1 .qa5),
    (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))))), (.ask0, (.ask1
    .qa5), (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))))]), (5, [((.ask1 .qa5), (.ask1
    .qa5), (.askL .qa6 (.ask1 .qa6)))])])]), (25, [(0, [(6, [((.askR .qa6 (.ask1 .qa5)), .ask0,
    (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))))])])]), (26, [(0, [(5, [((.ask1 .qa5), .ask0, (.askRR
    .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))))]), (6, [((.askR .qa6 (.ask1 .qa5)),
    .ask0, (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 43 of the quiz tree: `bucketize (chainList leaves43)`. -/
def bleaves43 : QuizBuckets :=
  [(0, [(5, [(5, [((.ask1 .qa5), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.ask1 .qa5),
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askL .qa5 (.askLL .qa5 (.askR
    .qa5 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (6, [((.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0),
    ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askL
    .qa6 (.askL .qa6 (.ask1 .qa6))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askL .qa6 (.askL .qa6
    (.ask1 .qa5))), (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.askR .qa6
    (.ask1 .qa5)), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askL .qa6 (.askL .qa6 (.ask1
    .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1
    .qa5)), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), .ask0)])]), (6, [(0,
    [(.ask0, (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.askR .qa5 (.ask1
    .qa5)))), .ask0)]), (5, [((.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))),
    .ask0), ((.ask1 .qa5), (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0), ((.askR .qa5
    (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))),
    .ask0), ((.ask1 .qa5), (.askL .qa6 (.askR .qa5 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.ask1
    .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))), .ask0)]), (6, [((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0),
    ((.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askL .qa6 (.ask1
    .qa5)), (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)), .ask0), ((.askR .qa6
    (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0)])]), (15, [(5, [((.ask1 .qa5), (.askLL .qa5
    (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askLL .qa5 (.askL .qa5 (.ask1
    .qa5))), .ask0)]), (6, [((.askR .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))),
    .ask0)])]), (16, [(5, [((.ask1 .qa5), (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))), .ask0)])])]), (5, [(0, [(5, [((.ask1 .qa5), .ask0, (.askR .qa5 (.askL .qa6 (.ask1
    .qa5)))), ((.ask1 .qa5), .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), .ask0,
    (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa5 (.ask1
    .qa5)))]), (6, [((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.askRR .qa6 (.askL
    .qa5 (.ask1 .qa5))))), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.askL .qa6
    (.ask1 .qa5)))), ((.askR .qa6 (.askR .qa6 (.ask1 .qa6))), .ask0, (.askR .qa5 (.ask1 .qa5))),
    ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), ((.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)),
    .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1
    .qa5)))])]), (15, [(6, [((.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))),
    (.ask1 .qa5))])])]), (6, [(0, [(0, [(.ask0, .ask0, (.askLR .qa6 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))))]), (5, [((.ask1 .qa5), .ask0, (.askR .qa6
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.ask1
    .qa5), .ask0, (.askR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))),
    ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.ask1 .qa5), .ask0, (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))))]), (6, [((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6
    (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askR
    .qa6 (.ask1 .qa5)), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))),
    ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5)))])])]), (25, [(0, [(5, [((.ask1
    .qa5), .ask0, (.askRR .qa5 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))))]), (6, [((.askL .qa6 (.ask1
    .qa5)), .ask0, (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))))])]), (5, [(6, [((.askR .qa6 (.ask1
    .qa5)), (.ask1 .qa5), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))])])]), (26, [(0, [(5, [((.ask1
    .qa5), .ask0, (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))), ((.ask1
    .qa5), .ask0, (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 47 of the quiz tree: `bucketize (chainList leaves47)`. -/
def bleaves47 : QuizBuckets :=
  [(0, [(5, [(5, [((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5))), .ask0), ((.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), (.askL .qa5
    (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askR .qa7 (.askL
    .qa5 (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa5
    (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5)))), .ask0), ((.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1
    .qa5)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5))), .ask0), ((.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), (.askL .qa5 (.ask1
    .qa5)), .ask0), ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))),
    .ask0), ((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0),
    ((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.askL
    .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa5
    (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1
    .qa5)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (6, [((.askR
    .qa6 (.askR .qa7 (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))), (.askL .qa5 (.ask1
    .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askLR .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))
    (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1
    .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5))), .ask0), ((.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.askL .qa5 (.ask1
    .qa5)), .ask0), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))),
    .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))), (.askL .qa5 (.ask1
    .qa5)), .ask0), ((.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0),
    ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askLR .qa5
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)), .ask0), ((.askLR .qa6 (.ask1 .qa5)
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1
    .qa5)), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (7, [((.askR .qa7 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa7 (.askL .qa5 (.ask1 .qa5))), (.askL .qa5
    (.ask1 .qa5)), .ask0), ((.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)),
    .ask0)]), (25, [((.askRR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.askL .qa5 (.ask1
    .qa5)), .ask0), ((.askRR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0)])]),
    (6, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa7 (.askR .qa5 (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5)))))), .ask0), ((.askLR .qa5 (.ask1 .qa5) (.askL .qa7 (.askR .qa6 (.ask1
    .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askR .qa7
    (.askL .qa5 (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa7 (.askR
    .qa5 (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), (.askL .qa6
    (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), .ask0), ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askLR .qa6 (.askLL .qa5 (.askR .qa6 (.ask1
    .qa5))) (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.ask1
    .qa5))), .ask0), ((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0),
    ((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askLR .qa5 (.ask1
    .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5
    (.ask1 .qa5)), (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)), .ask0),
    ((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0)]), (6, [((.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5)), (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), .ask0),
    ((.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))), (.askLR .qa6 (.ask1 .qa5) (.askR .qa5
    (.ask1 .qa5))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.askR .qa5 (.ask1
    .qa5)))), .ask0), ((.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1
    .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))),
    .ask0), ((.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0),
    ((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR .qa5 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.askL
    .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5)), .ask0)]), (7, [((.askR .qa7 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))), .ask0), ((.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0)]),
    (26, [((.askRR .qa6 (.askLR .qa5 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa6))), (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5))), .ask0)])]), (7, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askL .qa7 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa7 (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa7 (.askR .qa5 (.ask1
    .qa5))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), .ask0)]),
    (6, [((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa7 (.askR .qa5 (.ask1 .qa5))), .ask0),
    ((.askR .qa6 (.ask1 .qa5)), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), .ask0)])]), (15, [(5,
    [((.askR .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), .ask0),
    ((.askR .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)])]), (16, [(6,
    [((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askLL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5
    (.ask1 .qa5)))), .ask0)])])]), (6, [(0, [(0, [(.ask0, .ask0, (.askLR .qa6 (.askL .qa6 (.askL
    .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))))]), (5, [((.ask1
    .qa5), .ask0, (.askR .qa6 (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))))),
    ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))))), ((.askR .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), ((.askL
    .qa5 (.ask1 .qa5)), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5),
    .ask0, (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6
    (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5))))), ((.ask1
    .qa5), .ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))]), (6, [((.askR .qa6 (.askR .qa5 (.ask1
    .qa5))), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), ((.askL .qa6
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL
    .qa6 (.ask1 .qa5)), .ask0, (.askLR .qa6 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)))),
    ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5))))), ((.askR
    .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))), ((.askR .qa6
    (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), ((.askR .qa6 (.ask1
    .qa5)), .ask0, (.askR .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5))))), ((.askR .qa6 (.ask1 .qa5)),
    .ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))])]), (5, [(0, [(.ask0, (.askL .qa5 (.askL .qa6
    (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askLR .qa6
    (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.askL .qa5 (.ask1
    .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa5 (.askL .qa6 (.ask1
    .qa5))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.ask1 .qa5), (.askLR .qa6 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5))), (.ask0, (.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1
    .qa5)))), (.ask0, (.askR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))), (.ask0,
    (.ask1 .qa5), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.ask0, (.askL .qa5 (.ask1 .qa5)),
    (.askL .qa6 (.ask1 .qa5)))]), (5, [((.ask1 .qa5), (.ask1 .qa5), (.askR .qa6 (.askL .qa6 (.askR
    .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), (.askR .qa5 (.ask1 .qa5)), (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))), ((.ask1 .qa5), (.ask1 .qa5), (.askR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))),
    ((.ask1 .qa5), (.ask1 .qa5), (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), (.ask1
    .qa5), (.askR .qa6 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.askL .qa6 (.ask1 .qa6))), (.askL .qa5
    (.ask1 .qa5)), (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), (.ask1
    .qa5), (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askR
    .qa6 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askL .qa6 (.ask1 .qa5)), (.askLR .qa6 (.askR .qa6
    (.askR .qa6 (.ask1 .qa6))) (.askR .qa5 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.ask1 .qa5)),
    (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))), (.ask0, (.askR .qa6 (.askL
    .qa5 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))), (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.askR .qa5 (.ask1
    .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.askL .qa6 (.ask1
    .qa5))), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLR
    .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askLR .qa6
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL
    .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.askL .qa5
    (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))),
    (.ask0, (.askL .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askL .qa6
    (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.ask0, (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))), (.askL .qa6 (.ask1 .qa5)))]), (5, [((.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1
    .qa5)), (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)),
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)), (.askL .qa6
    (.askR .qa5 (.ask1 .qa5))))]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)),
    (.askR .qa6 (.ask1 .qa5)))])]), (7, [(0, [(.ask0, (.askL .qa7 (.askLR .qa5 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askL .qa7 (.askLR .qa5 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askL .qa7 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)))]), (5, [((.ask1 .qa5), (.askR .qa7 (.askL .qa5
    (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))))])]), (16, [(6, [((.askR
    .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1
    .qa6))])])]), (7, [(0, [(5, [((.ask1 .qa5), .ask0, (.askLR .qa7 (.askLR .qa5 (.ask1 .qa5)
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa6)))), ((.ask1 .qa5), .ask0,
    (.askR .qa7 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))))), ((.askR .qa5 (.ask1 .qa5)),
    .ask0, (.askR .qa7 (.askL .qa5 (.askR .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa7
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))))]), (6, [((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa7
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.askLR .qa7
    (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5)))),
    (.ask0, (.ask1 .qa5), (.askL .qa7 (.askR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))))),
    (.ask0, (.askL .qa5 (.ask1 .qa5)), (.askL .qa7 (.askR .qa5 (.askL .qa5 (.ask1 .qa5))))), (.ask0,
    (.ask1 .qa5), (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))]), (5, [((.ask1 .qa5), (.ask1
    .qa5), (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), (.ask1 .qa5), (.askR
    .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), (.ask1 .qa5), (.askL .qa7 (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), (.ask1 .qa5), (.askR .qa7 (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5)))))])]), (6, [(0, [(.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa7 (.askR .qa5
    (.askR .qa5 (.ask1 .qa5)))))])])]), (15, [(5, [(5, [((.ask1 .qa5), (.askL .qa5 (.askL .qa6
    (.ask1 .qa5))), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))), ((.ask1 .qa5), (.askL .qa5 (.ask1
    .qa5)), (.askLL .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), (.askL .qa5 (.ask1 .qa5)),
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))])])]), (16, [(5, [(5, [((.askL .qa5 (.ask1 .qa5)),
    (.askL .qa5 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), (.askL .qa5
    (.ask1 .qa5)), (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))))])])]), (25, [(5, [(5, [((.askR .qa5
    (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), ((.askR .qa5
    (.ask1 .qa5)), (.ask1 .qa5), (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))), ((.askR .qa5 (.ask1
    .qa5)), (.ask1 .qa5), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))])])]), (26, [(5, [(5, [((.askR
    .qa5 (.ask1 .qa5)), (.askR .qa5 (.ask1 .qa5)), (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.askR
    .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 49 of the quiz tree: `bucketize (chainList leaves49)`. -/
def bleaves49 : QuizBuckets :=
  [(0, [(5, [(5, [((.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5)),
    .ask0), ((.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0),
    ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askRR
    .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa5
    (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (6, [((.askR .qa6 (.askR .qa5 (.askL .qa6
    (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askR .qa5 (.askL .qa5 (.ask1
    .qa5)))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1
    .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0)])]), (6, [(5, [((.askLR .qa5 (.ask1 .qa5) (.askLR
    .qa7 (.ask1 .qa5) (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa6 (.ask1
    .qa5))), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askLR .qa5 (.ask1 .qa5) (.askRR .qa5
    (.askR .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa5 (.ask1
    .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0)])])]), (6, [(0, [(5, [((.askLR .qa5 (.askR .qa5
    (.ask1 .qa5)) (.ask1 .qa6)), .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.askR
    .qa5 (.ask1 .qa5))), .ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))), ((.askR .qa5
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askR .qa5 (.askR
    .qa5 (.ask1 .qa5))), .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askR .qa5 (.askL .qa5
    (.ask1 .qa5))), .ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)),
    .ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), ((.askR .qa5 (.askR .qa5 (.ask1 .qa5))), .ask0,
    (.askR .qa6 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.askR .qa5 (.ask1 .qa5))), .ask0, (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5))), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), .ask0, (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askLR .qa6 (.askL .qa5 (.ask1 .qa5))
    (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5)))), (.ask0, (.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.askR .qa5
    (.ask1 .qa5))))), (.ask0, (.ask1 .qa5), (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))),
    (.ask0, (.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))))]), (5, [((.ask1
    .qa5), (.ask1 .qa5), (.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), (.ask1
    .qa5), (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))), ((.askR .qa5 (.ask1 .qa5)), (.ask1
    .qa5), (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), (.ask1 .qa5), (.askL .qa6 (.askR
    .qa5 (.ask1 .qa5)))), ((.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)))]),
    (6, [((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askL .qa6 (.askR .qa5 (.askL .qa5 (.ask1
    .qa5)))))])]), (6, [(0, [(.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askLR .qa5 (.ask1
    .qa6) (.askL .qa5 (.ask1 .qa5))))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5
    (.askL .qa5 (.ask1 .qa5))))), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askLR .qa6 (.askL .qa5 (.ask1
    .qa5)) (.ask1 .qa5)))]), (5, [((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), (.askR .qa6
    (.ask1 .qa5)))])])]), (7, [(5, [(0, [(.ask0, (.ask1 .qa5), (.askL .qa7 (.askLR .qa5 (.ask1 .qa5)
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))))])])]), (15, [(6, [(5, [((.askR .qa5 (.ask1 .qa5)),
    (.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))])])]), (16, [(5, [(5,
    [((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa5 (.ask1
    .qa5))))])])])]

/-- The buckets of leaf list 51 of the quiz tree: `bucketize (chainList leaves51)`. -/
def bleaves51 : QuizBuckets :=
  [(0, [(5, [(0, [(.ask0, (.askL .qa5 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1
    .qa5))), .ask0), (.ask0, (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0), (.ask0,
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askL .qa5 (.askL .qa5 (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))))), .ask0), (.ask0, (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1
    .qa5)))), .ask0), (.ask0, (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)]), (5, [((.ask1 .qa5),
    (.askL .qa5 (.askLL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0)])]), (6, [(0, [(.ask0, (.askL .qa6
    (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), .ask0), (.ask0, (.askLR .qa6 (.askL .qa6
    (.ask1 .qa5)) (.ask1 .qa5)), .ask0), (.ask0, (.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))), .ask0), (.ask0, (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))), .ask0), (.ask0,
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0)]), (5, [((.ask1 .qa5), (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))),
    .ask0)])]), (15, [(5, [((.ask1 .qa5), (.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))),
    .ask0), ((.ask1 .qa5), (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0)])]), (16,
    [(5, [((.ask1 .qa5), (.askLL .qa6 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1
    .qa5)))), .ask0), ((.ask1 .qa5), (.askLL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5))), .ask0), ((.ask1 .qa5), (.askLL .qa6 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1
    .qa5))), .ask0)])])]), (5, [(0, [(5, [((.ask1 .qa5), .ask0, (.askR .qa5 (.askR .qa6 (.ask1
    .qa5)))), ((.ask1 .qa5), .ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))]), (6, [((.askR .qa6
    (.ask1 .qa5)), .ask0, (.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa6 (.askL .qa5 (.ask1
    .qa5)))))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askRR .qa6 (.askLR .qa5 (.askR .qa6
    (.ask1 .qa5)) (.ask1 .qa5))))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askLR .qa6
    (.ask1 .qa6) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))))), ((.askR .qa6 (.ask1 .qa5)), .ask0,
    (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR
    .qa5 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askRR .qa5 (.askR
    .qa5 (.ask1 .qa5))))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))))), (.ask0, (.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5)), (.ask0, (.ask1 .qa5), (.askR .qa5
    (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1
    .qa6)))), (.ask1 .qa5)), (.ask0, (.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)))])]), (15,
    [(5, [((.ask1 .qa5), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)))]), (6,
    [((.askR .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1
    .qa5)))])]), (16, [(6, [((.askR .qa6 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa5 (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5))))), (.ask1 .qa5))])])]), (6, [(0, [(5, [((.ask1 .qa5), .ask0, (.askLR .qa6
    (.ask1 .qa5) (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))))), ((.ask1
    .qa5), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))))), ((.ask1
    .qa5), .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askLR .qa6 (.ask1
    .qa5) (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))))]), (6, [((.ask1 .qa6), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1
    .qa5))))])]), (5, [(0, [(.ask0, (.ask1 .qa5), (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6
    (.ask1 .qa6)))))])]), (15, [(5, [((.ask1 .qa5), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR
    .qa6 (.ask1 .qa5)))])])]), (25, [(0, [(5, [((.ask1 .qa5), .ask0, (.askRR .qa5 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5)))))]), (6, [((.askR .qa6 (.ask1 .qa5)), .ask0, (.askRR .qa5 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5)))))])]), (5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askRR .qa5 (.askR .qa6
    (.ask1 .qa5))))])]), (6, [(5, [((.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)), (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5))))])])]), (26, [(0, [(5, [((.ask1 .qa5), .ask0, (.askRR .qa6 (.askLR .qa5
    (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askRR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askRR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))))])])])]

/-- The buckets of leaf list 53 of the quiz tree: `bucketize (chainList leaves53)`. -/
def bleaves53 : QuizBuckets :=
  [(0, [(5, [(5, [((.ask1 .qa5), (.askL .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0),
    ((.ask1 .qa5), (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), .ask0), ((.ask1 .qa5),
    (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0), ((.ask1 .qa5), (.askL .qa5 (.askL
    .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))),
    .ask0)]), (6, [((.askL .qa6 (.askL .qa6 (.ask1 .qa6))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))),
    .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0),
    ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askR .qa6
    (.ask1 .qa5)), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.ask1 .qa5)),
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL
    .qa5 (.ask1 .qa5))), .ask0)])]), (6, [(5, [((.ask1 .qa5), (.askL .qa6 (.askLR .qa6 (.ask1 .qa5)
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askLR .qa5 (.askR
    .qa6 (.ask1 .qa5)) (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5))))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0),
    ((.ask1 .qa5), (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))), .ask0), ((.ask1 .qa5),
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0), ((.askL .qa5 (.ask1 .qa5)), (.askL
    .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0)]), (6, [((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL
    .qa5 (.askR .qa6 (.ask1 .qa5)))), .ask0), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0),
    ((.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0)])]), (15, [(5,
    [((.ask1 .qa5), (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0)])])]), (5, [(0,
    [(5, [((.ask1 .qa5), .ask0, (.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), ((.ask1 .qa5),
    .ask0, (.askR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askLR .qa5
    (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askR .qa5 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))]), (6,
    [((.askR .qa6 (.askR .qa6 (.ask1 .qa6))), .ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))),
    ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), ((.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), ((.askR .qa6
    (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), ((.askL .qa6 (.ask1
    .qa5)), .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0,
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5))))])])]), (6, [(0, [(5, [((.ask1 .qa5), .ask0, (.askR .qa6 (.askLR .qa6 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askLR .qa5
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askLR .qa5 (.askR
    .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))),
    ((.ask1 .qa5), .ask0, (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)))), ((.ask1 .qa5),
    .ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))), ((.askR .qa5 (.ask1 .qa5)), .ask0,
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))]), (6, [((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6
    (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5)))), ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6
    (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))),
    ((.askR .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 54 of the quiz tree: `bucketize (chainList leaves54)`. -/
def bleaves54 : QuizBuckets :=
  [(0, [(5, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))),
    .ask0), ((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0),
    ((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.ask1
    .qa5)), (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.ask1
    .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)]), (6, [((.askR .qa6 (.ask1 .qa5)),
    (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1
    .qa5)), (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0), ((.askR .qa6 (.askR .qa5
    (.ask1 .qa5))), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.ask1 .qa5)),
    (.askLR .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1
    .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)])]), (6, [(5, [((.askR .qa5 (.ask1
    .qa5)), (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.ask1 .qa5)),
    (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL
    .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))), .ask0)])])]), (7, [(0, [(5, [((.ask1 .qa5),
    .ask0, (.askR .qa7 (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))))])])]),
    (25, [(5, [(6, [((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5))))])])]), (26, [(5, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)),
    (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 55 of the quiz tree: `bucketize (chainList leaves55)`. -/
def bleaves55 : QuizBuckets :=
  [(0, [(5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), .ask0)])])]), (5, [(0, [(15, [((.askLL .qa5
    (.askL .qa5 (.ask1 .qa5))), .ask0, (.ask1 .qa5))])])])]

/-- The buckets of leaf list 57 of the quiz tree: `bucketize (chainList leaves57)`. -/
def bleaves57 : QuizBuckets :=
  [(0, [(0, [(5, [((.askL .qa5 (.askL .qa6 (.askL .qa6 (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))))))), .ask0, .ask0), ((.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5)), .ask0,
    .ask0), ((.askL .qa5 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))), .ask0, .ask0),
    ((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askL .qa5 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5)))), .ask0, .ask0), ((.askL .qa5 (.ask1 .qa5)), .ask0, .ask0)]), (6, [((.askLR .qa6
    (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))), .ask0, .ask0), ((.askL .qa6 (.askR .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0, .ask0), ((.askL .qa6 (.askR .qa6 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))))), .ask0, .ask0), ((.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), .ask0, .ask0), ((.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, .ask0),
    ((.askL .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa6 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5)), .ask0, .ask0), ((.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0, .ask0)])]), (5, [(5,
    [((.ask1 .qa5), (.ask1 .qa5), .ask0)]), (6, [((.askL .qa6 (.askR .qa6 (.askLL .qa6 (.askR .qa5
    (.ask1 .qa5))))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))),
    (.ask1 .qa5), .ask0), ((.askL .qa6 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))), (.ask1
    .qa5), .ask0), ((.askR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0),
    ((.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0)]), (26, [((.askRR
    .qa6 (.askL .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), .ask0)])]), (6, [(0, [(.ask0,
    (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))), .ask0), (.ask0,
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))), .ask0)]), (5,
    [((.ask1 .qa5), (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))))),
    .ask0), ((.ask1 .qa5), (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0)])])]), (5,
    [(0, [(6, [((.askL .qa6 (.ask1 .qa5)), .ask0, (.ask1 .qa5))]), (15, [((.askLL .qa5 (.askL .qa6
    (.askR .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askLL .qa5 (.askL .qa6 (.ask1 .qa5))),
    .ask0, (.ask1 .qa5)), ((.askLL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0, (.ask1 .qa5))]), (16,
    [((.askLL .qa6 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))), .ask0, (.ask1 .qa5))])]),
    (5, [(0, [(.ask0, (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0,
    (.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5))])]), (6, [(0, [(.ask0, (.askR .qa6 (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)),
    (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5)),
    (.ask0, (.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5))]), (5, [((.ask1 .qa5), (.askL .qa6 (.ask1
    .qa6)), (.ask1 .qa5))])]), (26, [(0, [(.ask0, (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5))), (.ask1 .qa5))])])]), (6, [(0, [(6, [((.askL .qa6 (.askR .qa6 (.ask1
    .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6
    (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa6))), (.askR .qa6 (.ask1
    .qa5))), (.ask0, (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1
    .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5)))])]), (6, [(0, [(.ask0,
    (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa6))])]), (25, [(0, [(.ask0,
    (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)))])]), (26, [(0, [(.ask0,
    (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.askR .qa6 (.ask1
    .qa5)))])])]), (15, [(5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))))])])]), (16, [(5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLL .qa6 (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa5
    (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 63 of the quiz tree: `bucketize (chainList leaves63)`. -/
def bleaves63 : QuizBuckets :=
  [(0, [(0, [(5, [((.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))),
    .ask0, .ask0), ((.askLR .qa5 (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))),
    .ask0, .ask0), ((.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))),
    .ask0, .ask0), ((.askLR .qa5 (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), .ask0,
    .ask0), ((.askR .qa5 (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), .ask0, .ask0),
    ((.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0, .ask0),
    ((.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0, .ask0),
    ((.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), .ask0, .ask0),
    ((.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa5
    (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0, .ask0), ((.askR .qa5 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa5 (.ask1 .qa6) (.askL .qa6 (.ask1
    .qa5))), .ask0, .ask0), ((.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), .ask0, .ask0),
    ((.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa5 (.ask1 .qa5)
    (.ask1 .qa5)), .ask0, .ask0)]), (6, [((.askLR .qa6 (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5)))) (.ask1 .qa5)), .ask0, .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5))))), .ask0, .ask0), ((.askLR .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))
    (.askR .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa7
    (.askR .qa5 (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.askR .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6
    (.askL .qa6 (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6)))
    (.ask1 .qa5)), .ask0, .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1
    .qa6)))), .ask0, .ask0), ((.askLR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5
    (.ask1 .qa5))), .ask0, .ask0), ((.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa6 (.askL .qa6
    (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1
    .qa5)), .ask0, .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))),
    .ask0, .ask0), ((.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))), .ask0,
    .ask0), ((.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))), .ask0, .ask0),
    ((.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, .ask0), ((.askLR .qa6
    (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa6 (.ask1 .qa5)
    (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa6 (.askR .qa6 (.askL .qa6
    (.ask1 .qa5))) (.ask1 .qa5)), .ask0, .ask0), ((.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askLR .qa6 (.askL .qa6 (.ask1 .qa5))
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa6 (.askL .qa6 (.ask1 .qa5))
    (.ask1 .qa5)), .ask0, .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), .ask0,
    .ask0), ((.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0, .ask0), ((.askLR .qa6
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)), .ask0, .ask0)]), (7, [((.askLR .qa7 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))
    (.ask1 .qa5)), .ask0, .ask0), ((.askLR .qa7 (.ask1 .qa5) (.askL .qa5 (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5
    (.ask1 .qa5))), .ask0, .ask0), ((.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6
    (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1
    .qa5)), .ask0, .ask0), ((.askLR .qa7 (.ask1 .qa5) (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))),
    .ask0, .ask0), ((.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))), .ask0,
    .ask0), ((.askLR .qa7 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))), .ask0, .ask0),
    ((.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askLR .qa7
    (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))), .ask0, .ask0)])]), (5, [(5, [((.askR .qa5
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askRR .qa6
    (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askR .qa6 (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5))))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1
    .qa5), .ask0), ((.askR .qa5 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0),
    ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5), .ask0)]),
    (6, [((.askLR .qa6 (.ask1 .qa5) (.askRR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))), (.ask1
    .qa5), .ask0), ((.askR .qa6 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))), (.ask1 .qa5),
    .ask0), ((.askR .qa6 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askR
    .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askL .qa6
    (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), (.ask1 .qa5), .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askRR .qa6 (.askL .qa5 (.ask1
    .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), (.ask1
    .qa5), .ask0), ((.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0),
    ((.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askL
    .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))),
    (.ask1 .qa5), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR
    .qa6 (.ask1 .qa5)), (.askR .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))),
    (.ask1 .qa5), .ask0)]), (7, [((.askR .qa7 (.askL .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))),
    (.ask1 .qa5), .ask0), ((.askR .qa7 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), (.ask1
    .qa5), .ask0), ((.askR .qa7 (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))), (.ask1 .qa5),
    .ask0), ((.askR .qa7 (.askLR .qa5 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))), (.ask1
    .qa5), .ask0), ((.askR .qa7 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0),
    ((.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askLR .qa7 (.askR
    .qa5 (.ask1 .qa5)) (.ask1 .qa5)), (.ask1 .qa5), .ask0)]), (25, [((.askRR .qa5 (.askR .qa5 (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))))), (.askR .qa5 (.ask1 .qa5)), .ask0)]), (26, [((.askRR .qa6
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), .ask0)]), (27,
    [((.askRR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)),
    .ask0)])]), (6, [(5, [((.askR .qa5 (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), (.askL
    .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), (.askL .qa6
    (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1
    .qa5)), .ask0), ((.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)),
    .ask0), ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5
    (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0)]), (6, [((.askR .qa6 (.askL .qa7 (.askR .qa5
    (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1
    .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askR .qa6 (.askL .qa6
    (.ask1 .qa5))), .ask0), ((.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)),
    .ask0), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6
    (.askR .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)),
    (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)),
    .ask0)]), (7, [((.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)),
    .ask0)]), (25, [((.askRR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), (.askR .qa6 (.ask1
    .qa5)), .ask0), ((.askRR .qa5 (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), (.askR .qa6
    (.ask1 .qa5)), .ask0)])]), (7, [(6, [((.askR .qa6 (.ask1 .qa5)), (.askR .qa7 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askR .qa7 (.askL .qa5 (.ask1
    .qa5))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)),
    .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.ask1 .qa5)),
    ((.askL .qa5 (.ask1 .qa5)), .ask0, (.ask1 .qa5))]), (6, [((.askLR .qa6 (.askLL .qa7 (.askR .qa5
    (.askR .qa5 (.ask1 .qa5)))) (.ask1 .qa5)), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa5 (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5))))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa7 (.askR .qa5
    (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))),
    .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0, (.ask1
    .qa5)), ((.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa6
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askLR .qa6 (.askLL .qa6 (.askR
    .qa5 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa5 (.askR .qa6
    (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))),
    .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askL .qa5 (.ask1
    .qa5))), ((.askL .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR
    .qa5 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askL .qa5 (.ask1 .qa5))), ((.askL .qa6
    (.askL .qa5 (.ask1 .qa5))), .ask0, (.ask1 .qa5))]), (7, [((.askL .qa7 (.askR .qa5 (.askL .qa7
    (.askR .qa5 (.ask1 .qa5))))), .ask0, (.ask1 .qa5)), ((.askL .qa7 (.askR .qa5 (.askR .qa7 (.askL
    .qa5 (.ask1 .qa5))))), .ask0, (.ask1 .qa5)), ((.askL .qa7 (.askLR .qa7 (.ask1 .qa5) (.askR .qa5
    (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5
    (.askL .qa6 (.ask1 .qa5))))), .ask0, (.ask1 .qa5)), ((.askL .qa7 (.askR .qa5 (.askL .qa5 (.ask1
    .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0,
    (.ask1 .qa5)), ((.askLR .qa7 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))), .ask0, (.ask1 .qa5))]),
    (15, [((.askLL .qa5 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0, (.askL .qa5
    (.ask1 .qa5)))]), (16, [((.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))),
    .ask0, (.askL .qa5 (.ask1 .qa5)))]), (17, [((.askLL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6
    (.ask1 .qa5)))), .ask0, (.askL .qa5 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.askR .qa5 (.ask1
    .qa5)), (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5))),
    (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)))]), (6,
    [((.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.ask1 .qa5)), ((.askR .qa6 (.ask1 .qa5)), (.ask1
    .qa5), (.ask1 .qa5))]), (15, [((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.askL
    .qa5 (.ask1 .qa5)))]), (25, [((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1
    .qa5)), (.ask1 .qa5))])]), (6, [(0, [(.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askR .qa7
    (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLR .qa5 (.ask1
    .qa6) (.askL .qa5 (.ask1 .qa6)))), (.ask0, (.askR .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))),
    (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL
    .qa6 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askL .qa6 (.ask1
    .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))), (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL
    .qa5 (.ask1 .qa5)))]), (25, [((.askRR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.askR .qa6
    (.ask1 .qa5)), (.ask1 .qa5)), ((.askRR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1
    .qa5)), (.ask1 .qa5)), ((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)),
    (.ask1 .qa5))]), (26, [((.askRR .qa6 (.askL .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)),
    (.ask1 .qa5)), ((.askRR .qa6 (.askL .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), (.ask1
    .qa5))])]), (7, [(0, [(.ask0, (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), (.askL .qa5
    (.ask1 .qa5))), (.ask0, (.askR .qa7 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))),
    (.ask0, (.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa7
    (.askL .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5)), (.askL .qa5 (.ask1 .qa5)))]), (6, [((.askR .qa6 (.ask1 .qa5)), (.askR .qa7 (.askL .qa6
    (.ask1 .qa5))), (.ask1 .qa5))])]), (25, [(0, [(.ask0, (.askRR .qa5 (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))),
    (.askL .qa5 (.ask1 .qa5)))]), (6, [((.askR .qa6 (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))), (.ask1 .qa5))])]), (26, [(0, [(.ask0, (.askRR .qa6 (.askLR .qa5 (.askR .qa5 (.ask1
    .qa5)) (.ask1 .qa6))), (.askL .qa5 (.ask1 .qa5)))])]), (27, [(0, [(.ask0, (.askRR .qa7 (.askLR
    .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)))])])]), (6, [(0, [(5,
    [((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1
    .qa5))))), ((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askL .qa6 (.askR .qa6 (.ask1
    .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL
    .qa5 (.ask1 .qa5)), .ask0, (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.askR .qa6
    (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.ask1 .qa5), .ask0, (.askR .qa6 (.askR .qa6
    (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.ask1 .qa5),
    .ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))]), (6, [((.askL .qa6 (.askR .qa7 (.askL .qa5
    (.ask1 .qa5)))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5)))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askL .qa6
    (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1
    .qa5))), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)),
    .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1
    .qa5)))]), (7, [((.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0, (.askL .qa6 (.ask1
    .qa5)))]), (15, [((.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), .ask0, (.askL .qa6
    (.ask1 .qa5))), ((.askLL .qa5 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0,
    (.askL .qa6 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askR
    .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.ask0, (.askLR .qa5 (.askR .qa5 (.ask1 .qa6))
    (.ask1 .qa6)), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)),
    (.askL .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.ask1 .qa5)),
    (.askLR .qa6 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1
    .qa5)), (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.ask1
    .qa5)), (.askL .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.ask1
    .qa5)), (.askL .qa6 (.ask1 .qa5)))]), (5, [((.ask1 .qa5), (.ask1 .qa5), (.askL .qa6 (.askR .qa6
    (.askL .qa6 (.ask1 .qa5))))), ((.ask1 .qa5), (.ask1 .qa5), (.askL .qa6 (.askR .qa6 (.ask1
    .qa5)))), ((.ask1 .qa5), (.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.ask1 .qa5),
    (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)))]), (15, [((.askLL .qa5 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5))), ((.askLL .qa5 (.askR .qa6 (.ask1 .qa5))),
    (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5))), ((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.ask1
    .qa5), (.askL .qa6 (.ask1 .qa5)))]), (16, [((.askLL .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1
    .qa5), (.askL .qa6 (.ask1 .qa5))), ((.askLL .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5),
    (.askL .qa6 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR
    .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)))])]), (7, [(0, [(.ask0,
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)))])]), (25, [(0, [(.ask0,
    (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)))])]), (27, [(0, [(.ask0,
    (.askRR .qa7 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))))), (.askL .qa6
    (.ask1 .qa5)))])])]), (7, [(0, [(5, [((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askL .qa7
    (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askL .qa7 (.askR
    .qa5 (.ask1 .qa5)))), ((.ask1 .qa5), .ask0, (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))]), (6,
    [((.askL .qa6 (.ask1 .qa5)), .ask0, (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))),
    ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))), ((.askL .qa6 (.ask1
    .qa5)), .ask0, (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.askR .qa5
    (.ask1 .qa5)), (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.ask1
    .qa5)), (.askL .qa7 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa6))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa7 (.askR .qa5 (.ask1
    .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))]), (5,
    [((.ask1 .qa5), (.ask1 .qa5), (.askL .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), ((.ask1
    .qa5), (.ask1 .qa5), (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))]), (6, [((.askL .qa6
    (.ask1 .qa5)), (.ask1 .qa5), (.askL .qa7 (.askR .qa6 (.ask1 .qa5))))])]), (6, [(0, [(.ask0,
    (.askR .qa6 (.ask1 .qa5)), (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))]), (5, [((.ask1 .qa5), (.ask1
    .qa6), (.askLR .qa7 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))), ((.ask1 .qa5), (.ask1 .qa6),
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))])])]), (15, [(0, [(5, [((.askL .qa5 (.ask1 .qa5)),
    .ask0, (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))])]), (5, [(0, [(.ask0, (.askR .qa5 (.ask1
    .qa5)), (.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.ask1
    .qa5)), (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))))]), (5, [((.ask1 .qa5), (.ask1 .qa5), (.askLL
    .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))]), (6, [((.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5),
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))])]), (6, [(0, [(.ask0, (.askR .qa6 (.ask1 .qa5)),
    (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))))])])]), (16, [(0, [(5, [((.askL .qa5 (.ask1 .qa5)),
    .ask0, (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))))])]), (5, [(0, [(.ask0, (.askR .qa5 (.ask1
    .qa5)), (.askLL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)))))]), (5, [((.askL .qa5
    (.ask1 .qa5)), (.ask1 .qa5), (.askLL .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), (.askR
    .qa5 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))))])]), (6, [(5, [((.askL .qa5 (.ask1
    .qa5)), (.askR .qa6 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))))])])]), (17, [(5,
    [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6
    (.ask1 .qa5)))))])]), (6, [(0, [(.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLL .qa7 (.askR .qa5
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)))))])])])]

/-- The buckets of leaf list 65 of the quiz tree: `bucketize (chainList leaves65)`. -/
def bleaves65 : QuizBuckets :=
  [(0, [(0, [(6, [((.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))),
    .ask0, .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0,
    .ask0), ((.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))), .ask0, .ask0),
    ((.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa6
    (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0, .ask0)]), (7, [((.askLR .qa7 (.askR
    .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))), .ask0,
    .ask0), ((.askLR .qa7 (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))), .ask0,
    .ask0), ((.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))), .ask0, .ask0)])]),
    (5, [(6, [((.askR .qa6 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), (.ask1 .qa5),
    .ask0), ((.askR .qa6 (.askR .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5))))), (.ask1 .qa5), .ask0),
    ((.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR
    .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa5 (.askL .qa5
    (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))),
    (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)),
    .ask0), ((.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0)]), (7,
    [((.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), (.ask1 .qa5),
    .ask0), ((.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.askR .qa5 (.ask1
    .qa5)), .ask0), ((.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.askR .qa5 (.ask1
    .qa5)), .ask0)])]), (6, [(6, [((.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), (.askR .qa6
    (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))),
    .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), .ask0)])])]), (5,
    [(0, [(6, [((.askL .qa6 (.ask1 .qa5)), .ask0, (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5))))), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))), ((.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))), .ask0, (.ask1
    .qa5)), ((.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.askL .qa5 (.ask1 .qa5))),
    ((.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))), .ask0, (.ask1 .qa5)),
    ((.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5))),
    ((.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))),
    ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.askL
    .qa6 (.ask1 .qa5))), .ask0, (.askL .qa5 (.ask1 .qa5))), ((.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askLR .qa6 (.ask1 .qa5) (.askL .qa5 (.ask1
    .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askL .qa5 (.ask1 .qa5)))]),
    (7, [((.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))), .ask0, (.ask1
    .qa5))])]), (5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askLR .qa5 (.ask1 .qa6)
    (.askL .qa5 (.ask1 .qa6))))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1
    .qa5))))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))]), (6,
    [((.askR .qa6 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.ask1 .qa5))]), (25, [((.askRR .qa5
    (.askL .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)))])]), (6, [(0,
    [(.ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa6)))), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.askLR .qa6 (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa6)))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa5
    (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askLL .qa5 (.askL
    .qa5 (.ask1 .qa5))))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))))]), (6, [((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), (.ask1
    .qa5)), ((.askR .qa6 (.askL .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5))]),
    (25, [((.askRR .qa5 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6)))), (.askR .qa6 (.ask1
    .qa5)), (.ask1 .qa5)), ((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)),
    (.askL .qa5 (.ask1 .qa5)))]), (26, [((.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))), (.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5))])]), (8, [(0, [(.ask0, (.askLR .qa8 (.ask1
    .qa5) (.askL .qa5 (.ask1 .qa5))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))])])]), (6, [(0, [(6,
    [((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa6
    (.ask1 .qa5)), .ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), ((.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)), .ask0, (.askL .qa6 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.askR .qa5 (.ask1
    .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))))]), (6, [((.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), (.askL
    .qa5 (.ask1 .qa5)), (.ask1 .qa6)), ((.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5)))), ((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)))]),
    (7, [((.askR .qa7 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)))])]), (6,
    [(0, [(.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))])])]), (7, [(6,
    [(0, [(.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.ask1
    .qa5)))])])]), (15, [(0, [(6, [((.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0,
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))), ((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0,
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))])]), (5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)),
    (.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.ask1 .qa5)),
    (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))))])])]), (16, [(5, [(6, [((.askR .qa6 (.askL
    .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 67 of the quiz tree: `bucketize (chainList leaves67)`. -/
def bleaves67 : QuizBuckets :=
  [(0, [(0, [(6, [((.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa6 (.ask1 .qa5))),
    .ask0, .ask0), ((.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa5 (.ask1 .qa5))),
    .ask0, .ask0)])]), (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))))), .ask0), (.ask0, (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)),
    .ask0), (.ask0, (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), .ask0),
    (.ask0, (.askR .qa6 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0), (.ask0, (.askR
    .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0), (.ask0, (.askR .qa6 (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5)))), .ask0), (.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))),
    .ask0), (.ask0, (.askR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0), (.ask0, (.askLR
    .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askL
    .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0), (.ask0,
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))),
    .ask0)]), (5, [((.ask1 .qa5), (.askR .qa6 (.askL .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))),
    .ask0), ((.ask1 .qa5), (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0), ((.ask1
    .qa5), (.askR .qa6 (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))), .ask0), ((.ask1 .qa5),
    (.askL .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0)])]), (16, [(5, [((.askL .qa5 (.ask1 .qa5)), (.askLL
    .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askLL .qa5 (.askR
    .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.ask1 .qa5))]),
    (6, [((.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askLR .qa6
    (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL
    .qa6 (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.ask1 .qa5))]),
    (16, [((.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))), .ask0, (.ask1
    .qa5))])]), (6, [(0, [(.ask0, (.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5))])]), (25, [(0, [(.ask0,
    (.askRR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askRR .qa5 (.askR
    .qa6 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))), (.ask1
    .qa5))])]), (26, [(0, [(.ask0, (.askRR .qa6 (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))))), (.ask1 .qa5))])])]), (6, [(0, [(5, [((.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5)))), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askL .qa6
    (.ask1 .qa5)))]), (6, [((.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0, (.ask1
    .qa6))]), (15, [((.askLL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1 .qa5)))]),
    (16, [((.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))), .ask0, (.askL .qa6
    (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)))])])]), (25, [(0, [(5,
    [((.askL .qa5 (.ask1 .qa5)), .ask0, (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))])])]), (26, [(0,
    [(5, [((.askL .qa5 (.ask1 .qa5)), .ask0, (.askRR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))))),
    ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 69 of the quiz tree: `bucketize (chainList leaves69)`. -/
def bleaves69 : QuizBuckets :=
  [(0, [(0, [(6, [((.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.askR .qa5
    (.ask1 .qa5)))), .ask0, .ask0)])]), (6, [(0, [(.ask0, (.askLR .qa6 (.askL .qa6 (.askL .qa5
    (.ask1 .qa5))) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0)])])]), (5, [(0, [(5, [((.askL
    .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa6 (.ask1 .qa5))),
    .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0, (.ask1
    .qa5)), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.ask1 .qa5))]), (6, [((.askL .qa6 (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5
    (.ask1 .qa5))), ((.askL .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)),
    ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askR .qa5 (.ask1
    .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5))),
    ((.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0, (.ask1 .qa5))]), (15, [((.askLL .qa5 (.askL .qa6
    (.askR .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askLL .qa5 (.askL .qa5 (.ask1 .qa5))),
    .ask0, (.ask1 .qa5))]), (16, [((.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))), .ask0, (.ask1 .qa5))])]), (5, [(0, [(.ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5))),
    (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askR
    .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.ask1 .qa5)),
    (.ask1 .qa5))])]), (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask1
    .qa5)), (.ask0, (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0,
    (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askL .qa6 (.askL .qa5
    (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)),
    (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5)),
    (.ask0, (.askR .qa6 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.ask1
    .qa5)), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1
    .qa5))])]), (25, [(0, [(.ask0, (.askRR .qa5 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1
    .qa5))])]), (26, [(0, [(.ask0, (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))), (.ask1 .qa5)), (.ask0, (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5))), (.ask1 .qa5))])])]), (6, [(0, [(5, [((.askL .qa5 (.askLL .qa6 (.askR .qa5 (.ask1
    .qa5)))), .ask0, (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.askR .qa6 (.ask1
    .qa5))), .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0,
    (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))), ((.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))),
    .ask0, (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0,
    (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askL .qa6 (.askL .qa6 (.ask1
    .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.ask1
    .qa5)), .ask0, (.askL .qa6 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.askL .qa6 (.ask1 .qa5))),
    .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0,
    (.askR .qa6 (.ask1 .qa5))), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1
    .qa5))), ((.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, (.askL .qa6
    (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5)))]), (15, [((.askLL
    .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.askR
    .qa5 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask0,
    (.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR
    .qa5 (.ask1 .qa5)), (.askR .qa6 (.askR .qa6 (.ask1 .qa6)))), (.ask0, (.askR .qa5 (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.askL
    .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askR .qa6
    (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5))),
    (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5)))]), (15, [((.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))),
    (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.ask1
    .qa5)))])]), (25, [(0, [(.ask0, (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5)))]), (5, [((.ask1 .qa5), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1
    .qa5)))])])])]

/-- The buckets of leaf list 73 of the quiz tree: `bucketize (chainList leaves73)`. -/
def bleaves73 : QuizBuckets :=
  [(0, [(0, [(6, [((.askLR .qa6 (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askRR .qa6
    (.askL .qa5 (.ask1 .qa5)))), .ask0, .ask0)])]), (5, [(6, [((.askR .qa6 (.askR .qa7 (.askLR .qa5
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa7
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6
    (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5)))), (.askR .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askL .qa6
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1
    .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1
    .qa5), .ask0), ((.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0),
    ((.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askL
    .qa5 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))),
    (.ask1 .qa5), .ask0)]), (7, [((.askLR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa6))), (.ask1 .qa5), .ask0), ((.askR .qa7 (.askL .qa5
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa7 (.askL .qa5 (.askR
    .qa5 (.ask1 .qa5)))), (.askR .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa7 (.askL .qa5 (.askL .qa5
    (.ask1 .qa5)))), (.ask1 .qa5), .ask0)])]), (6, [(6, [((.askLR .qa6 (.ask1 .qa5) (.askL .qa7
    (.askR .qa5 (.ask1 .qa5)))), (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0), ((.askLR .qa6
    (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR
    .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6
    (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askL .qa5
    (.askR .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askR .qa5 (.ask1
    .qa5))), (.askR .qa6 (.ask1 .qa5)), .ask0)]), (7, [((.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0)])])]), (5, [(0, [(6, [((.askL .qa6 (.askL .qa6
    (.ask1 .qa5))), .ask0, (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), ((.askLR .qa6 (.askR .qa6 (.ask1
    .qa5)) (.askR .qa6 (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa6 (.ask1
    .qa5))), .ask0, (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0,
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), ((.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)),
    .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askL .qa5 (.ask1
    .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))), ((.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askL
    .qa5 (.ask1 .qa5)))]), (7, [((.askLR .qa7 (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa7 (.askR .qa5
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa7 (.askR .qa5 (.askL
    .qa5 (.ask1 .qa5)))), .ask0, (.askL .qa5 (.ask1 .qa5))), ((.askL .qa7 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))), .ask0, (.ask1 .qa5))])]), (5, [(0, [(.ask0, (.askR .qa5 (.askR .qa6 (.ask1
    .qa5))), (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5))), (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.ask1
    .qa5)), (.askL .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.askL .qa7
    (.askR .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)),
    (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.askR .qa7 (.askL
    .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5
    (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askR .qa6 (.ask1
    .qa5)))), (.ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0,
    (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5
    (.ask1 .qa5)))]), (6, [((.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5),
    (.ask1 .qa5)), ((.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5), (.askR .qa5 (.ask1
    .qa5))), ((.askR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), (.ask1 .qa5)),
    ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5), (.ask1 .qa5)), ((.askR .qa6 (.ask1
    .qa5)), (.ask1 .qa5), (.ask1 .qa5))]), (7, [((.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5)))), (.ask1 .qa5), (.ask1 .qa5)), ((.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))),
    (.ask1 .qa5), (.ask1 .qa5)), ((.askL .qa7 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5),
    (.ask1 .qa5)), ((.askR .qa7 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), (.ask1
    .qa5))]), (15, [((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa5 (.askL .qa6
    (.ask1 .qa5)))), ((.askLL .qa5 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa5 (.ask1
    .qa5))), ((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa5 (.ask1 .qa5)))]),
    (16, [((.askLL .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), (.askL .qa5 (.ask1
    .qa5))), ((.askLL .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa5 (.ask1 .qa5)))]),
    (25, [((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.ask1
    .qa5)), ((.askRR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5)),
    ((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5))]), (26,
    [((.askRR .qa6 (.askL .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), (.askR .qa5 (.ask1
    .qa5))), ((.askRR .qa6 (.askL .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5))])]),
    (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa7 (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))),
    (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLR .qa5 (.askR .qa7 (.askL
    .qa6 (.ask1 .qa5))) (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))),
    (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.askL .qa5
    (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))), (.askL
    .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))),
    (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)),
    (.askLR .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5))), (.ask0, (.askLR .qa6 (.ask1
    .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6
    (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)))]), (6, [((.askR .qa6 (.askR .qa6 (.ask1 .qa5))),
    (.askL .qa6 (.askL .qa6 (.ask1 .qa6))), (.askL .qa5 (.ask1 .qa5))), ((.askR .qa6 (.askR .qa6
    (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5)), ((.askR .qa6 (.ask1 .qa5)), (.askL
    .qa6 (.ask1 .qa5)), (.ask1 .qa5))])]), (7, [(0, [(.ask0, (.askR .qa7 (.askL .qa6 (.askL .qa5
    (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa7 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa7 (.askL .qa5 (.ask1 .qa5))),
    (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.ask1
    .qa5)))])]), (25, [(0, [(.ask0, (.askRR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.askL
    .qa5 (.ask1 .qa5))), (.ask0, (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1
    .qa5)))])])]), (6, [(0, [(6, [((.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa5
    (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR
    .qa5 (.ask1 .qa5))))), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL .qa6 (.askL .qa6 (.ask1
    .qa5))), .ask0, (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), ((.askL .qa6 (.askL .qa5 (.ask1
    .qa5))), .ask0, (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.askL .qa6 (.ask1
    .qa5))), .ask0, (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), ((.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)), .ask0, (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.askLR .qa6 (.ask1 .qa5) (.askR .qa6
    (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askLR .qa6 (.askR .qa6 (.ask1 .qa5))
    (.ask1 .qa5)), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5)))), ((.askLR .qa6 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))), .ask0, (.askR .qa6
    (.ask1 .qa5))), ((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa5 (.ask1
    .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), ((.askL
    .qa6 (.ask1 .qa5)), .ask0, (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), ((.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))))]), (7, [((.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0,
    (.askL .qa6 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL
    .qa7 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))))), (.ask0, (.askLR .qa5 (.ask1 .qa5)
    (.askL .qa7 (.askR .qa6 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1
    .qa5)), (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.ask1 .qa5)),
    (.askL .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLR .qa6 (.askLL .qa5
    (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askR
    .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0,
    (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5))),
    (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1
    .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)))]), (6, [((.askL .qa6
    (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5))), ((.askR .qa6
    (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5))), ((.askL .qa6 (.askR .qa5
    (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askLR .qa6
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))),
    (.ask0, (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))), (.askLR .qa6 (.ask1 .qa5) (.askR
    .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.askR .qa5
    (.ask1 .qa5))))), (.ask0, (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa6
    (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))))), (.ask0, (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1
    .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), (.ask0,
    (.askR .qa6 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1
    .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))),
    (.askL .qa6 (.ask1 .qa5)))]), (6, [((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), (.askL
    .qa6 (.ask1 .qa5)))])]), (7, [(0, [(.ask0, (.askR .qa7 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6
    (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa6 (.ask1
    .qa5)))])]), (26, [(0, [(.ask0, (.askRR .qa6 (.askLR .qa5 (.askR .qa5 (.ask1 .qa5)) (.ask1
    .qa6))), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))])])]), (7, [(0, [(6, [((.askL .qa6 (.ask1
    .qa5)), .ask0, (.askL .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), ((.askL .qa6
    (.ask1 .qa5)), .ask0, (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))),
    ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))])]), (5,
    [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa7 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))),
    (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))),
    (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa5
    (.ask1 .qa5)), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))]), (6, [((.askL .qa6 (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5)))), (.ask1 .qa5), (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))])]), (6, [(0,
    [(.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))),
    (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))])])]), (15, [(5,
    [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))),
    (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))))])])]), (16, [(6,
    [(0, [(.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askLL .qa6 (.askLR .qa5 (.ask1 .qa6)
    (.askL .qa5 (.ask1 .qa5)))))]), (6, [((.ask1 .qa6), (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))), (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 74 of the quiz tree: `bucketize (chainList leaves74)`. -/
def bleaves74 : QuizBuckets :=
  [(0, [(5, [(7, [((.askR .qa7 (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))),
    (.ask1 .qa5), .ask0)])])]), (5, [(5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL
    .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5
    (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1
    .qa5))))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))]), (26,
    [((.askRR .qa6 (.askL .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.ask1
    .qa5)))])]), (6, [(0, [(.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5)) (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.askL .qa6
    (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLR .qa5 (.askLL .qa5 (.askL .qa5 (.ask1
    .qa5))) (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))))]), (25, [((.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), (.askL
    .qa5 (.ask1 .qa5)))])])]), (6, [(5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL
    .qa5 (.askR .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5
    (.askR .qa5 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askLR .qa5 (.ask1
    .qa5) (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 80 of the quiz tree: `bucketize (chainList leaves80)`. -/
def bleaves80 : QuizBuckets :=
  [(0, [(5, [(0, [(.ask0, (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))), .ask0), (.ask0, (.askLR .qa5 (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6
    (.ask1 .qa5))))), .ask0), (.ask0, (.askLR .qa5 (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5))), .ask0), (.ask0, (.askR .qa5 (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))),
    .ask0), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))))),
    .ask0), (.ask0, (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))),
    .ask0), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))),
    .ask0), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0),
    (.ask0, (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0), (.ask0,
    (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa5 (.ask1 .qa6)
    (.askL .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5))), .ask0), (.ask0, (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0), (.ask0,
    (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)), .ask0)]), (5, [((.ask1 .qa5), (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (6, [((.askL .qa6
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askL
    .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askL .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askL .qa6 (.askR
    .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))),
    (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askR .qa6 (.ask1
    .qa5))), .ask0), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askL .qa6
    (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))),
    (.ask1 .qa5), .ask0)]), (7, [((.askL .qa7 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))), .ask0), ((.askL .qa7 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6 (.ask1
    .qa5))), .ask0), ((.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.ask1 .qa5), .ask0),
    ((.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (15, [((.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (16, [((.askLL .qa6 (.askR
    .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0)])]), (6, [(0, [(.ask0, (.askLR .qa6
    (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa6
    (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), .ask0), (.ask0, (.askLR .qa6
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa6
    (.askL .qa6 (.ask1 .qa5)) (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa6
    (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa6
    (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa6 (.ask1 .qa5)
    (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))), .ask0), (.ask0, (.askLR .qa6 (.askLL .qa6 (.askR .qa6
    (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa6 (.askL .qa5 (.ask1
    .qa5)) (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa6 (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5))) (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1
    .qa5))), .ask0), (.ask0, (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))),
    .ask0), (.ask0, (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)), .ask0),
    (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0), (.ask0,
    (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa6
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa6 (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa6 (.askL .qa6
    (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa6 (.askL .qa6
    (.ask1 .qa5)) (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5))), .ask0), (.ask0, (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0), (.ask0,
    (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)), .ask0)]), (5, [((.ask1 .qa5), (.askLR .qa6 (.askLL .qa7 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.ask1 .qa5)), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askL .qa7 (.askR
    .qa5 (.ask1 .qa5))))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), .ask0),
    ((.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5),
    (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askLR .qa6 (.askLL .qa6 (.askR .qa5
    (.ask1 .qa5))) (.ask1 .qa5)), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1
    .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0),
    ((.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.ask1 .qa5),
    (.askL .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0),
    ((.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5))), .ask0)]), (6, [((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR .qa7 (.askL
    .qa5 (.ask1 .qa5)))), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.askL .qa6
    (.ask1 .qa5)))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5)))), .ask0), ((.askL .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0),
    ((.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.ask1
    .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)),
    .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0)]), (7, [((.askL .qa7
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askL .qa7 (.askR
    .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0)])]), (7, [(0, [(.ask0, (.askLR .qa7 (.askR .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa7 (.ask1
    .qa5) (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa7 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa7 (.askL
    .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa7 (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa7 (.ask1 .qa5) (.askL
    .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL
    .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa7 (.askR .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1
    .qa5))), .ask0), (.ask0, (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))),
    .ask0), (.ask0, (.askLR .qa7 (.askL .qa6 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))), .ask0)]), (5,
    [((.ask1 .qa5), (.askL .qa7 (.askR .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), .ask0),
    ((.ask1 .qa5), (.askL .qa7 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))), .ask0), ((.ask1
    .qa5), (.askL .qa7 (.askLR .qa7 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5),
    (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5))))), .ask0), ((.ask1
    .qa5), (.askL .qa7 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa7
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askLR .qa7 (.ask1 .qa5) (.askL
    .qa5 (.ask1 .qa5))), .ask0)]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askL .qa7 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5)))), .ask0)])]), (15, [(5, [((.askL .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askL
    .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0)]), (6, [((.askL .qa6 (.ask1 .qa5)),
    (.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), .ask0), ((.askL .qa6 (.ask1 .qa5)),
    (.askLL .qa5 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0)])]), (16, [(5,
    [((.askL .qa5 (.ask1 .qa5)), (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))),
    .ask0)])]), (17, [(5, [((.askL .qa5 (.ask1 .qa5)), (.askLL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR
    .qa6 (.ask1 .qa5)))), .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askR .qa6 (.ask1 .qa5))),
    .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askL .qa6
    (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5)))]), (6, [((.askL
    .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0, (.askR .qa5 (.ask1 .qa5))),
    ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6))),
    ((.askL .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0, (.askLR .qa5 (.ask1 .qa5) (.ask1
    .qa5))), ((.askLR .qa6 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, (.askR .qa5
    (.ask1 .qa5))), ((.askL .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))),
    ((.askL .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0, (.askLR .qa5 (.ask1 .qa5) (.ask1
    .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5)))]), (7, [((.askL .qa7
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa7 (.askR
    .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa6)), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa7 (.askR .qa5 (.ask1 .qa5))), .ask0,
    (.askR .qa5 (.ask1 .qa5))), ((.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1
    .qa5)))]), (15, [((.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), .ask0, (.askR .qa5
    (.ask1 .qa5))), ((.askLL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5)))]),
    (16, [((.askLL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askR .qa5
    (.ask1 .qa5)))]), (17, [((.askLL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))),
    .ask0, (.askR .qa5 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.askR .qa5 (.askR .qa7 (.askL .qa5
    (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))),
    (.ask1 .qa5)), (.ask0, (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askRR .qa6 (.askL .qa6 (.ask1
    .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask1
    .qa5)), (.ask0, (.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0,
    (.askR .qa5 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5))]), (6, [((.askL .qa6
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5), (.ask1 .qa5)), ((.askL .qa6 (.askR .qa6
    (.ask1 .qa5))), (.ask1 .qa5), (.ask1 .qa5)), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), (.ask1
    .qa5), (.ask1 .qa5)), ((.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.ask1 .qa5))]), (7, [((.askL
    .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), (.ask1 .qa5)), ((.askL .qa7 (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), (.ask1 .qa5))]), (15, [((.askLL .qa5 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), (.ask1 .qa5))]), (16, [((.askLL .qa6 (.askR .qa6
    (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5)), ((.askLL .qa6 (.askR .qa6 (.ask1
    .qa5))), (.ask1 .qa5), (.askR .qa5 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askLR .qa6 (.ask1
    .qa5) (.askRR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))), (.ask1 .qa5)), (.ask0, (.askR .qa6
    (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askLR
    .qa7 (.ask1 .qa5) (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa6 (.askL .qa6
    (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))),
    (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5)),
    (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5)),
    (.ask0, (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6
    (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askL .qa6 (.ask1
    .qa5))), (.askR .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0,
    (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askR
    .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5))]), (5,
    [((.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5)), ((.ask1 .qa5), (.askR .qa6 (.ask1
    .qa5)), (.ask1 .qa5))]), (7, [((.askL .qa7 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5)), (.ask1 .qa5))]), (15, [((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5)), (.ask1 .qa5))])]), (7, [(0, [(.ask0, (.askR .qa7 (.askL .qa5 (.askR .qa7 (.askL .qa5
    (.ask1 .qa5))))), (.ask1 .qa5)), (.ask0, (.askR .qa7 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5))))), (.ask1 .qa5)), (.ask0, (.askR .qa7 (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.ask1
    .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa7 (.askLR .qa5 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5)))
    (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa7 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))),
    (.ask1 .qa5)), (.ask0, (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5)),
    (.ask0, (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)), (.ask1 .qa5))])]), (15, [(5,
    [((.askL .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5))]), (6,
    [((.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1
    .qa5)), ((.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)),
    ((.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5))])]), (16,
    [(6, [((.askL .qa6 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)),
    ((.askL .qa6 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5))])]), (25,
    [(0, [(.ask0, (.askRR .qa5 (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), (.askR .qa5
    (.ask1 .qa5)))]), (5, [((.ask1 .qa5), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askR .qa5
    (.ask1 .qa5)))])]), (26, [(0, [(.ask0, (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5))
    (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)))])]), (27, [(0, [(.ask0, (.askRR .qa7 (.askLR .qa5
    (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)))])])]), (6, [(0, [(5,
    [((.askL .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.askR .qa6 (.ask1 .qa5))),
    ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5)))))), ((.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa6))), .ask0, (.askR .qa6 (.ask1
    .qa5))), ((.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa6 (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5))))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5
    (.askL .qa6 (.ask1 .qa5))))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))), ((.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa6 (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5))))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5)))]), (6, [((.askL
    .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)),
    .ask0, (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6
    (.ask1 .qa5)))]), (7, [((.askL .qa7 (.askR .qa5 (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1
    .qa5)))]), (15, [((.askLL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5)))]),
    (17, [((.askLL .qa7 (.askR .qa5 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)))), .ask0,
    (.askR .qa6 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.askR .qa5 (.askR .qa6 (.askL .qa7 (.askR
    .qa5 (.ask1 .qa5))))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa7 (.askL .qa6
    (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1
    .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL
    .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)))]), (7,
    [((.askLR .qa7 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)), (.ask1 .qa5), (.ask1 .qa6)), ((.askLR
    .qa7 (.ask1 .qa5) (.ask1 .qa5)), (.ask1 .qa5), (.ask1 .qa6))]), (16, [((.askLL .qa6 (.askR .qa6
    (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5)))])]), (6, [(0, [(.ask0,
    (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR
    .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1
    .qa5)), (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.askL .qa6 (.ask1 .qa5))),
    (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5))), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5))), (.ask0,
    (.askR .qa6 (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL
    .qa6 (.ask1 .qa5)))])]), (7, [(0, [(.ask0, (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))),
    (.askR .qa6 (.ask1 .qa5)))])]), (25, [(0, [(.ask0, (.askRR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askRR .qa5 (.askR .qa5 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))))), (.askR .qa6 (.ask1 .qa5)))]), (5, [((.ask1 .qa5), (.askRR .qa5 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), ((.ask1 .qa5), (.askRR .qa5 (.askL .qa6
    (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5))), ((.ask1 .qa5), (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))), (.askR .qa6 (.ask1 .qa5)))])]), (26, [(5, [((.ask1 .qa5), (.askRR .qa6 (.askL .qa6
    (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5))), ((.ask1 .qa5), (.askRR .qa6 (.askL .qa5 (.ask1
    .qa5))), (.askR .qa6 (.ask1 .qa5)))])])]), (7, [(0, [(5, [((.askL .qa5 (.ask1 .qa5)), .ask0,
    (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR
    .qa7 (.askL .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askLR .qa7 (.ask1 .qa6)
    (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))),
    ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))]), (6, [((.askL .qa6
    (.ask1 .qa5)), .ask0, (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))])]), (6, [(0, [(.ask0, (.askR .qa6
    (.ask1 .qa5)), (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa6 (.ask1
    .qa5)), (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5)))]), (5, [((.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)), (.askR .qa7 (.askL
    .qa6 (.ask1 .qa5))))])])]), (25, [(0, [(5, [((.askL .qa5 (.ask1 .qa5)), .ask0, (.askRR .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askRR .qa5
    (.askR .qa6 (.ask1 .qa5))))]), (6, [((.askL .qa6 (.ask1 .qa5)), .ask0, (.askRR .qa5 (.askR .qa6
    (.ask1 .qa5))))])]), (6, [(5, [((.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)), (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5))))])])]), (26, [(0, [(5, [((.askL .qa5 (.ask1 .qa5)), .ask0, (.askRR .qa6
    (.askLR .qa5 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa6))))])])]), (27, [(0, [(5, [((.askL .qa5
    (.ask1 .qa5)), .ask0, (.askRR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))))]), (6,
    [((.askL .qa6 (.ask1 .qa5)), .ask0, (.askRR .qa7 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.askR
    .qa5 (.ask1 .qa5))))))])])])]

/-- The buckets of leaf list 84 of the quiz tree: `bucketize (chainList leaves84)`. -/
def bleaves84 : QuizBuckets :=
  [(0, [(6, [(0, [(.ask0, (.askLR .qa6 (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askRR
    .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0)]), (5, [((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askLR .qa6 (.askR .qa6 (.ask1 .qa5))
    (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5))), .ask0), ((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)),
    .ask0), ((.ask1 .qa5), (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0), ((.askL
    .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.askL .qa5
    (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.ask1 .qa5), (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)), .ask0), ((.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0)]), (6,
    [((.askL .qa6 (.ask1 .qa5)), (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa5
    (.ask1 .qa5))), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR
    .qa5 (.ask1 .qa5))))), .ask0), ((.askR .qa6 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))), .ask0), ((.askL .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))), .ask0), ((.askL .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))), .ask0), ((.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5))), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5)), .ask0), ((.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)),
    .ask0), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa6
    (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.askR
    .qa5 (.ask1 .qa5))), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0), ((.askR .qa6 (.askL .qa5
    (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askL .qa6 (.askR .qa5 (.ask1 .qa5))),
    (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)), .ask0), ((.askL .qa6 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0)]),
    (7, [((.askL .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5)), .ask0), ((.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))), (.askL .qa6
    (.ask1 .qa5)), .ask0), ((.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1
    .qa5)), .ask0)])]), (7, [(5, [((.ask1 .qa5), (.askLR .qa7 (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askL .qa7
    (.askR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), .ask0), ((.askL .qa5 (.ask1 .qa5)),
    (.askL .qa7 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa7 (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0)]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askL .qa7 (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5))), .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.askL .qa6
    (.ask1 .qa5))), .ask0, (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), ((.askL .qa5
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa5 (.ask1
    .qa5)), .ask0, (.askR .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), ((.askL .qa5 (.askL .qa7
    (.askR .qa5 (.ask1 .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)),
    .ask0, (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))), ((.askL .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), .ask0,
    (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), ((.askL .qa5 (.askR .qa6 (.ask1 .qa5))),
    .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0,
    (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR
    .qa5 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))),
    ((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa5 (.ask1
    .qa5)), .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0,
    (.askR .qa5 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.askL .qa7 (.askR .qa5 (.askL .qa6 (.askL .qa5
    (.ask1 .qa5)))))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askLR
    .qa5 (.ask1 .qa5) (.askL .qa7 (.askR .qa6 (.ask1 .qa5))))), ((.askL .qa6 (.askR .qa7 (.askL .qa5
    (.ask1 .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa6 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), ((.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))),
    .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))), ((.askLR .qa6 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1
    .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0,
    (.askR .qa5 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askL .qa6 (.ask1
    .qa5)))), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL
    .qa6 (.ask1 .qa5)), .ask0, (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))),
    ((.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1
    .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5)))]), (7, [((.askL .qa7
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa7 (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa7 (.askR .qa5
    (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)),
    .ask0, (.askR .qa5 (.ask1 .qa5)))]), (15, [((.askLL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askLL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0,
    (.askR .qa5 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa7 (.askLR .qa5 (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa5))))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa7 (.askLR .qa5
    (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa7 (.askL
    .qa5 (.askL .qa5 (.ask1 .qa5))))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa6 (.askL .qa6
    (.ask1 .qa5)))), (.askR .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5))))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), (.ask1 .qa5)), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), (.askL
    .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5)),
    (.ask0, (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa6 (.askR
    .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askL .qa5 (.askR .qa5 (.ask1
    .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5))]), (5,
    [((.ask1 .qa5), (.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), ((.askR .qa5
    (.ask1 .qa5)), (.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5)), ((.ask1 .qa5), (.askR .qa6
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), ((.ask1 .qa5), (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))), (.ask1 .qa5)), ((.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5))]), (6,
    [((.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))),
    ((.askL .qa6 (.ask1 .qa5)), (.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5)), ((.askL .qa6
    (.ask1 .qa5)), (.askL .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5))]), (7, [((.askR .qa7 (.askL
    .qa5 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5))])]), (7,
    [(0, [(.ask0, (.askLR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))
    (.askL .qa6 (.ask1 .qa6))), (.ask1 .qa5)), (.ask0, (.askR .qa7 (.askL .qa5 (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa7 (.askL .qa5 (.askR .qa5 (.ask1
    .qa5)))), (.askR .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))), (.ask1 .qa5))]), (5, [((.ask1 .qa5), (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5)))), (.ask1 .qa5)), ((.ask1 .qa5), (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))),
    (.ask1 .qa5)), ((.ask1 .qa5), (.askL .qa7 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.ask1
    .qa5)), ((.ask1 .qa5), (.askR .qa7 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5))])]),
    (15, [(5, [((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))),
    (.ask1 .qa5)), ((.askL .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))), (.ask1
    .qa5)), ((.askL .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5))])]),
    (16, [(5, [((.askL .qa5 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5
    (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1
    .qa5))])]), (25, [(5, [((.ask1 .qa5), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), (.askRR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askR .qa5
    (.ask1 .qa5))), ((.ask1 .qa5), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1
    .qa5)))])]), (26, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askRR .qa6 (.askL .qa6 (.ask1 .qa5))),
    (.askR .qa5 (.ask1 .qa5))), ((.ask1 .qa5), (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))), (.askR .qa5
    (.ask1 .qa5)))])])]), (6, [(0, [(5, [((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa7
    (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))))), ((.askLR .qa5 (.askR .qa7 (.askL .qa6
    (.ask1 .qa5))) (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)),
    .ask0, (.askR .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))), ((.askL .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), .ask0,
    (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), ((.askL .qa5 (.askL .qa6 (.ask1 .qa5))),
    .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askLR .qa6
    (.ask1 .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5))))), ((.askL .qa5 (.ask1 .qa5)), .ask0,
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR
    .qa6 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))),
    ((.askLR .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1
    .qa5))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5))))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5)))]), (6, [((.askL
    .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askLR .qa6 (.askL .qa5 (.ask1 .qa5))
    (.ask1 .qa5))), ((.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))), .ask0, (.askR .qa6 (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5))))), ((.askL .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0,
    (.askR .qa6 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6 (.askL
    .qa5 (.ask1 .qa5))))), ((.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askR .qa6
    (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))))), ((.askL .qa6 (.askR .qa5 (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL
    .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), ((.askL .qa6 (.askL .qa5
    (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5))))]), (7, [((.askL .qa7 (.askR .qa5 (.ask1 .qa5))), .ask0, (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5)))), ((.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa6
    (.ask1 .qa5)))]), (16, [((.askLL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)))),
    .ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))])]), (6, [(0, [(.ask0, (.askLR .qa6 (.ask1 .qa5)
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))), (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.ask0, (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))), (.ask0,
    (.askLR .qa6 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))),
    (.ask0, (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0,
    (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR
    .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6
    (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askR
    .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)))]), (5, [((.askL .qa5 (.ask1 .qa5)), (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))), ((.ask1 .qa5), (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))), ((.ask1 .qa5), (.askR .qa6 (.ask1
    .qa5)), (.askL .qa6 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askR .qa6 (.ask1
    .qa5)), (.askL .qa6 (.ask1 .qa5)))]), (16, [((.askLL .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1
    .qa6), (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))])]), (7, [(0, [(.ask0, (.askR .qa7
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)))])])]), (7, [(0, [(5,
    [((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa7 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))),
    ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))),
    ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), ((.askL .qa5 (.ask1
    .qa5)), .ask0, (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))]), (6, [((.askL .qa6 (.askL .qa5 (.ask1
    .qa5))), .ask0, (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0,
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))])])]), (25, [(0, [(5, [((.askL .qa5 (.ask1 .qa5)),
    .ask0, (.askRR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)),
    .ask0, (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))])])]), (26, [(0, [(6, [((.askL .qa6 (.askL .qa5
    (.ask1 .qa5))), .ask0, (.askRR .qa6 (.askLR .qa5 (.askR .qa5 (.ask1 .qa5)) (.ask1
    .qa6))))])])])]

/-- The buckets of leaf list 86 of the quiz tree: `bucketize (chainList leaves86)`. -/
def bleaves86 : QuizBuckets :=
  [(0, [(5, [(5, [((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))),
    .ask0), ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0),
    ((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1
    .qa5)), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0)]), (6, [((.askR .qa6 (.ask1 .qa5)),
    (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), .ask0), ((.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))), (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa6
    (.askR .qa6 (.ask1 .qa5))), (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0),
    ((.askR .qa6 (.ask1 .qa5)), (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), .ask0),
    ((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (7, [((.askLR
    .qa7 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))),
    .ask0)])]), (6, [(5, [((.askLR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5)),
    (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)), (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))),
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)), .ask0)]), (6, [((.askR .qa6 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.askLR .qa5
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))), .ask0), ((.askLR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5)) (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0)])]), (7, [(5, [((.askR
    .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)),
    .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.askL
    .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.askR .qa6
    (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))),
    ((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5)))]), (6, [((.askL .qa6
    (.ask1 .qa5)), .ask0, (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))),
    ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5))), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askLR .qa5 (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askLR .qa5 (.askL .qa6 (.ask1 .qa5))
    (.ask1 .qa5))), ((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa5 (.ask1 .qa5)))]),
    (7, [((.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))))])]), (5, [(0, [(.ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.askL .qa6
    (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6 (.ask1
    .qa5)))), (.ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0,
    (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))))])]), (6, [(0, [(.ask0, (.askR
    .qa6 (.ask1 .qa5)), (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0,
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))),
    (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5)))), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)))])]), (7,
    [(0, [(.ask0, (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.askR .qa6 (.askR .qa5
    (.ask1 .qa5)))))])])]), (6, [(0, [(5, [((.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5))), .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askLR .qa5 (.askR .qa6 (.ask1 .qa5))
    (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askLR .qa5 (.ask1 .qa5) (.askR
    .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), .ask0,
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))]), (6, [((.askLR .qa6 (.ask1 .qa5) (.askLR .qa5 (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa5)))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa6 (.ask1
    .qa5)), .ask0, (.askLR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1
    .qa5)))])]), (5, [(0, [(.ask0, (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.ask1
    .qa5)), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askLR .qa5 (.askL .qa6 (.ask1
    .qa5)) (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLR .qa6
    (.ask1 .qa5) (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.askLR .qa6
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)) (.ask1 .qa5)), (.askL .qa6 (.ask1
    .qa5)))])])]), (7, [(0, [(5, [((.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0,
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.askR .qa5 (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5)))), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 87 of the quiz tree: `bucketize (chainList leaves87)`. -/
def bleaves87 : QuizBuckets :=
  [(0, [(5, [(5, [((.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0)]), (6,
    [((.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5)), .ask0)])])]),
    (5, [(5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))])])]),
    (6, [(5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))))])])])]

/-- The buckets of leaf list 92 of the quiz tree: `bucketize (chainList leaves92)`. -/
def bleaves92 : QuizBuckets :=
  [(0, [(5, [(0, [(.ask0, (.askLR .qa5 (.askL .qa7 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1
    .qa5))), .ask0), (.ask0, (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askR .qa7 (.askL .qa6 (.ask1
    .qa5)))), .ask0), (.ask0, (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa5 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1
    .qa6))) (.ask1 .qa6)), .ask0), (.ask0, (.askLR .qa5 (.askL .qa6 (.askL .qa6 (.askR .qa6 (.ask1
    .qa5)))) (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1
    .qa5))), .ask0), (.ask0, (.askLR .qa5 (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))
    (.askL .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askL .qa5 (.askLR .qa6 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5)))), .ask0), (.ask0, (.askLR .qa5 (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))) (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6
    (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1
    .qa5))), .ask0), (.ask0, (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0), (.ask0,
    (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0)]), (5, [((.ask1 .qa5), (.askL .qa5
    (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa5 (.askL
    .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), .ask0), ((.ask1 .qa5), (.askL .qa5 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askL .qa5 (.askL .qa5 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))))), .ask0), ((.ask1 .qa5), (.askL .qa5 (.askL .qa5 (.askL .qa6 (.askR .qa6
    (.ask1 .qa5))))), .ask0), ((.ask1 .qa5), (.askL .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))),
    .ask0), ((.ask1 .qa5), (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0), ((.ask1
    .qa5), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askL .qa5 (.askL .qa5
    (.ask1 .qa5))), .ask0)]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.askL .qa7
    (.askR .qa5 (.ask1 .qa5))))), .ask0), ((.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))),
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askLR
    .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5))), .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))),
    (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askL .qa6 (.askR .qa6 (.ask1 .qa5))), (.askL
    .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa6
    (.ask1 .qa5))), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))),
    .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askL .qa6
    (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)]), (7, [((.askL .qa7 (.askR .qa6
    (.ask1 .qa5))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askL .qa7 (.askR .qa5 (.ask1
    .qa5))), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa7 (.askL .qa5 (.ask1
    .qa5))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askL .qa7 (.askR .qa5 (.ask1
    .qa5))), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)])]), (6, [(0, [(.ask0, (.askLR .qa6
    (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa6
    (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa6 (.askL .qa5 (.askR .qa5
    (.ask1 .qa5))) (.ask1 .qa5)), .ask0), (.ask0, (.askLR .qa6 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5))) (.ask1 .qa5)), .ask0)]), (5, [((.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.askL .qa5 (.askR .qa5
    (.ask1 .qa5))))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))),
    .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.ask1
    .qa5), (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askLR .qa6
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0), ((.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))),
    .ask0)]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))),
    .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askL .qa6
    (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0)])]), (7, [(0, [(.ask0, (.askLR
    .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askL .qa6 (.ask1
    .qa6))), .ask0), (.ask0, (.askLR .qa7 (.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1
    .qa5)), .ask0), (.ask0, (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))),
    .ask0)]), (5, [((.ask1 .qa5), (.askL .qa7 (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))
    (.ask1 .qa5))), .ask0), ((.askL .qa5 (.ask1 .qa5)), (.askL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR
    .qa6 (.ask1 .qa5)))), .ask0), ((.askL .qa5 (.ask1 .qa5)), (.askL .qa7 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5))), .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5
    (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6)))), ((.askL .qa5 (.ask1 .qa5)), .ask0,
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askRR
    .qa5 (.askR .qa5 (.ask1 .qa5))))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))))]), (6, [((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa5 (.askLR
    .qa7 (.ask1 .qa6) (.ask1 .qa5)))), ((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0, (.askR .qa5
    (.askLR .qa6 (.ask1 .qa6) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))))), ((.askL .qa6 (.ask1
    .qa5)), .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0,
    (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5))))]), (8, [((.askLR .qa8 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)),
    .ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))])]), (5, [(0, [(.ask0, (.askLR .qa5 (.askR .qa6
    (.ask1 .qa5)) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5))), (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))), (.ask0, (.askR .qa5
    (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), (.askR .qa5 (.ask1 .qa5))), (.ask0,
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa7 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0,
    (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5))), (.ask1 .qa5)), (.ask0,
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR
    .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), (.askR .qa5 (.ask1 .qa5))), (.ask0, (.askLR .qa5
    (.ask1 .qa6) (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5)))), (.askR .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa7
    (.askL .qa5 (.ask1 .qa5)))), (.askR .qa5 (.ask1 .qa5))), (.ask0, (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5))),
    (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askR
    .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askR .qa5
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))), (.ask0, (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))), (.askR .qa5 (.ask1 .qa5))), (.ask0, (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa6)), (.ask1 .qa5)), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6))), (.ask1
    .qa5)), (.ask0, (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0,
    (.askLR .qa5 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)), (.ask1 .qa5)), (.ask0,
    (.askR .qa5 (.ask1 .qa5)), (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askLR .qa5 (.ask1
    .qa5) (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))),
    (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5))),
    (.ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5))), (.ask0, (.askLR .qa5
    (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)), (.ask1 .qa5)), (.ask0, (.askLR .qa5
    (.ask1 .qa5) (.ask1 .qa5)), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askR .qa5 (.ask1
    .qa5)))]), (5, [((.ask1 .qa5), (.ask1 .qa5), (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), ((.ask1
    .qa5), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)), ((.ask1 .qa5), (.askL .qa5 (.ask1
    .qa5)), (.ask1 .qa5)), ((.ask1 .qa5), (.ask1 .qa5), (.askR .qa5 (.ask1 .qa5)))]), (6, [((.ask1
    .qa6), (.ask1 .qa5), (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6))), ((.askR .qa6 (.ask1
    .qa6)), (.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5)), ((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5),
    (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))), ((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5),
    (.askR .qa5 (.ask1 .qa5))), ((.askL .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), (.ask1
    .qa5)), ((.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5)), ((.askL .qa6
    (.ask1 .qa5)), (.ask1 .qa5), (.askR .qa5 (.ask1 .qa5)))]), (7, [((.askLR .qa7 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5)), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5)), ((.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa6)), (.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5)), ((.askL .qa7 (.askR .qa6
    (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5)), ((.askL .qa7 (.askR .qa6 (.ask1
    .qa5))), (.ask1 .qa5), (.askR .qa5 (.ask1 .qa5))), ((.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)),
    (.ask1 .qa5), (.askR .qa5 (.ask1 .qa5))), ((.askL .qa7 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5
    (.ask1 .qa5)), (.ask1 .qa5)), ((.askR .qa7 (.askL .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1
    .qa5)), (.ask1 .qa5))])]), (6, [(0, [(.ask0, (.askR .qa6 (.ask1 .qa5)), (.askR .qa5 (.askR .qa7
    (.askL .qa5 (.ask1 .qa5))))), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5)))), (.ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))),
    (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.askR .qa5 (.ask1
    .qa5))), (.ask0, (.askL .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))), (.ask1
    .qa5)), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1
    .qa5))), (.ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)), (.askL .qa5 (.ask1
    .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask0,
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5))), (.ask0, (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askLR .qa6 (.askR .qa5 (.ask1 .qa5))
    (.ask1 .qa5)), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askR .qa5 (.ask1 .qa5)))]),
    (5, [((.ask1 .qa5), (.askL .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5))]), (6, [((.askL .qa6
    (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5)), ((.askL .qa6 (.ask1
    .qa5)), (.askL .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5))])]), (7, [(0, [(.ask0, (.askLR
    .qa7 (.askR .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5))])]), (15, [(5, [((.askL
    .qa5 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)))]), (6,
    [((.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5))),
    (.ask1 .qa5)), ((.askL .qa6 (.ask1 .qa5)), (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR .qa5
    (.ask1 .qa5)))])]), (16, [(6, [((.askL .qa6 (.ask1 .qa5)), (.askLL .qa6 (.askLR .qa5 (.askR .qa6
    (.ask1 .qa5)) (.ask1 .qa5))), (.ask1 .qa5))])])]), (6, [(0, [(5, [((.askL .qa5 (.ask1 .qa5)),
    .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))))]), (6, [((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))))])]), (5, [(0, [(.ask0, (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa7 (.askL
    .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askLR .qa5 (.askR .qa6 (.ask1 .qa5))
    (.ask1 .qa6)), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askL .qa5 (.askR .qa6 (.ask1 .qa5))),
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askR .qa6 (.askR .qa6
    (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5))),
    (.ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askL .qa5
    (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.ask1 .qa5), (.askLR .qa6
    (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))), (.ask0, (.askLR .qa5 (.ask1
    .qa5) (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askL .qa5 (.ask1 .qa5)), (.askL .qa6
    (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5)))]),
    (5, [((.ask1 .qa5), (.ask1 .qa5), (.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))), ((.ask1
    .qa5), (.ask1 .qa5), (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.ask1 .qa5), (.ask1 .qa5),
    (.askR .qa6 (.ask1 .qa5)))]), (6, [((.ask1 .qa6), (.askL .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL
    .qa6 (.ask1 .qa5))), ((.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5), (.askR .qa6 (.ask1 .qa5))),
    ((.ask1 .qa6), (.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)))]), (7, [((.askL .qa7 (.askR
    .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5))), ((.askL .qa7 (.ask1
    .qa5)), (.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5))), ((.askR .qa7 (.askL .qa5 (.ask1
    .qa5))), (.askL .qa5 (.ask1 .qa5)), (.ask1 .qa6))])]), (6, [(0, [(.ask0, (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5))), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askR .qa6 (.ask1
    .qa5)))]), (5, [((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))),
    (.ask1 .qa6)), ((.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)), (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), ((.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)))])]), (7, [(5,
    [((.ask1 .qa5), (.askL .qa7 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)))])])]), (7,
    [(0, [(6, [((.askL .qa6 (.ask1 .qa5)), .ask0, (.askLR .qa7 (.ask1 .qa5) (.askR .qa5 (.ask1
    .qa5))))])]), (5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askR .qa7 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))]),
    (5, [((.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askR .qa7 (.askR .qa6 (.ask1 .qa5))))])])]),
    (25, [(0, [(5, [((.askL .qa5 (.ask1 .qa5)), .ask0, (.askRR .qa5 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5))))), ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))))])]), (5, [(5, [((.ask1 .qa5), (.askL .qa5 (.ask1 .qa5)), (.askRR .qa5 (.askL .qa6
    (.ask1 .qa5)))), ((.ask1 .qa5), (.askL .qa5 (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))))])]), (6, [(0, [(.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), (.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5))))])])]), (26, [(6, [(5, [((.ask1 .qa5), (.askL .qa6 (.askR .qa5 (.ask1
    .qa5))), (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 94 of the quiz tree: `bucketize (chainList leaves94)`. -/
def bleaves94 : QuizBuckets :=
  [(0, [(6, [(5, [((.ask1 .qa5), (.askL .qa6 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))),
    .ask0), ((.ask1 .qa5), (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))),
    .ask0), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0),
    ((.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.ask1
    .qa5), (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0), ((.ask1 .qa5), (.askL .qa6
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0)]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askL .qa6
    (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)))), .ask0), ((.askL .qa6 (.ask1 .qa5)),
    (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askLR
    .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0)])]), (7, [(5, [((.ask1 .qa5), (.askL .qa7
    (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), .ask0)])])]), (5, [(0, [(5,
    [((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))),
    ((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), ((.askL
    .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)),
    .ask0, (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))), ((.askL .qa5 (.ask1 .qa5)), .ask0,
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))]), (6, [((.askL .qa6 (.ask1 .qa5)), .ask0, (.askLR .qa5
    (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0,
    (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), ((.askL .qa6 (.askL .qa5 (.ask1 .qa5))),
    .ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askLR .qa5
    (.ask1 .qa5) (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))), ((.askL .qa6 (.ask1 .qa5)), .ask0,
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))])]), (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))), (.askLR .qa5 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa6))), (.ask0, (.askLR .qa6 (.askL .qa6
    (.ask1 .qa5)) (.ask1 .qa5)), (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.ask1
    .qa5)), (.askR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))), (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))), (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))))]), (5, [((.ask1 .qa5), (.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))),
    (.ask1 .qa5)), ((.ask1 .qa5), (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1
    .qa5)), ((.ask1 .qa5), (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5))),
    ((.ask1 .qa5), (.askL .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5)), ((.ask1 .qa5), (.askR .qa6
    (.ask1 .qa5)), (.askR .qa5 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askR .qa6 (.ask1
    .qa5)), (.askR .qa5 (.ask1 .qa5)))])]), (15, [(6, [((.askL .qa6 (.ask1 .qa5)), (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)))])]), (16, [(5, [((.askL .qa5 (.ask1
    .qa5)), (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)))])])]), (6, [(0, [(5,
    [((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))),
    ((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5))))), ((.askL
    .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))))])]), (6, [(0,
    [(.ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))),
    (.ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))),
    (.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)))]), (5,
    [((.ask1 .qa5), (.askL .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1
    .qa5)))])])])]

/-- The buckets of leaf list 95 of the quiz tree: `bucketize (chainList leaves95)`. -/
def bleaves95 : QuizBuckets :=
  [(0, [(5, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)])]),
    (6, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))),
    .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))))])])]), (6, [(0, [(5, [((.askL .qa5 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5)))))])])])]

/-- The buckets of leaf list 96 of the quiz tree: `bucketize (chainList leaves96)`. -/
def bleaves96 : QuizBuckets :=
  [(0, [(5, [(0, [(.ask0, (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0), (.ask0,
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5))), .ask0)])])]), (5, [(0, [(15, [((.askLL .qa5 (.askL .qa5
    (.askL .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5))])])])]

/-- The buckets of leaf list 98 of the quiz tree: `bucketize (chainList leaves98)`. -/
def bleaves98 : QuizBuckets :=
  [(0, [(0, [(5, [((.askL .qa5 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5))),
    .ask0, .ask0), ((.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, .ask0), ((.askL .qa5
    (.askL .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askL .qa5 (.askL .qa5 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))))), .ask0, .ask0), ((.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0,
    .ask0), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0, .ask0)]), (6, [((.askL .qa6 (.askL .qa5
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), .ask0, .ask0), ((.askLR .qa6 (.askL .qa6 (.ask1 .qa5))
    (.ask1 .qa5)), .ask0, .ask0), ((.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0,
    .ask0), ((.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))), .ask0, .ask0), ((.askLR .qa6
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0, .ask0)])]), (5, [(5, [((.ask1 .qa5), (.askR .qa5
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0), ((.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5),
    .ask0), ((.ask1 .qa5), (.askR .qa5 (.ask1 .qa5)), .ask0)]), (6, [((.askLR .qa6 (.ask1 .qa5)
    (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))), (.ask1 .qa5), .ask0), ((.askL .qa6 (.ask1 .qa5)),
    (.askL .qa5 (.ask1 .qa5)), .ask0)])]), (6, [(5, [((.ask1 .qa5), (.askLR .qa6 (.ask1 .qa5) (.askL
    .qa6 (.askL .qa6 (.ask1 .qa6)))), .ask0)])]), (25, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askRR
    .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askLL .qa5 (.askL
    .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5))]), (6, [((.askL .qa6 (.askL .qa6 (.ask1 .qa5))),
    .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0, (.ask1 .qa5))]), (15,
    [((.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askLL .qa5
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5))]), (16, [((.askLL .qa6 (.askLR
    .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askLL .qa6
    (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askLL .qa6
    (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))), .ask0, (.ask1 .qa5))])]), (5, [(0,
    [(.ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))), (.ask1 .qa5))]), (15, [((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR .qa5
    (.ask1 .qa5)), (.ask1 .qa5))])]), (6, [(0, [(.ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa6
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askLR .qa6
    (.ask1 .qa5) (.askRR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askR .qa5
    (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5))]),
    (15, [((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5))])]),
    (25, [(0, [(.ask0, (.askRR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5))]), (6,
    [((.askL .qa6 (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5))])]), (26,
    [(0, [(.ask0, (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5)))),
    (.ask1 .qa5)), (.ask0, (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))),
    (.ask1 .qa5)), (.ask0, (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))),
    (.ask1 .qa5))])])]), (6, [(5, [(0, [(.ask0, (.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa6
    (.askL .qa5 (.ask1 .qa5))))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askRR .qa6
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0,
    (.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))), (.askR .qa6
    (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1
    .qa5))), (.ask0, (.askR .qa5 (.askRR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1
    .qa5))), (.ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5))), (.ask0,
    (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)))]), (15, [((.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5)))]), (16, [((.askLL .qa6
    (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))), (.ask1 .qa5), (.askR .qa6 (.ask1
    .qa5)))])]), (6, [(0, [(.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))), (.ask1
    .qa6))])]), (25, [(0, [(.ask0, (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askR .qa6
    (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 103 of the quiz tree: `bucketize (chainList leaves103)`. -/
def bleaves103 : QuizBuckets :=
  [(0, [(0, [(5, [((.askLR .qa5 (.askL .qa7 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5))),
    .ask0, .ask0), ((.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))),
    .ask0, .ask0), ((.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))),
    .ask0, .ask0), ((.askLR .qa5 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa6))) (.ask1 .qa6)),
    .ask0, .ask0), ((.askLR .qa5 (.askL .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5)),
    .ask0, .ask0), ((.askLR .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)), .ask0,
    .ask0), ((.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))), .ask0, .ask0),
    ((.askLR .qa5 (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askL .qa6 (.ask1 .qa5))),
    .ask0, .ask0), ((.askL .qa5 (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5
    (.ask1 .qa5)))), .ask0, .ask0), ((.askLR .qa5 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1
    .qa5)), .ask0, .ask0), ((.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))),
    .ask0, .ask0), ((.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))), .ask0,
    .ask0), ((.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0, .ask0), ((.askLR .qa5
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0, .ask0)]), (6, [((.askLR .qa6 (.askL .qa5 (.askR
    .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askLR .qa6 (.askL .qa5 (.askR
    .qa6 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, .ask0), ((.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR
    .qa6 (.ask1 .qa5))), .ask0, .ask0), ((.askLR .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1
    .qa5)), .ask0, .ask0), ((.askLR .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)),
    .ask0, .ask0)]), (7, [((.askLR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5))) (.askL .qa6 (.ask1 .qa6))), .ask0, .ask0), ((.askLR .qa7 (.askL .qa5 (.askL .qa6 (.askL
    .qa5 (.ask1 .qa5)))) (.ask1 .qa5)), .ask0, .ask0), ((.askLR .qa7 (.askL .qa5 (.ask1 .qa5))
    (.askL .qa5 (.ask1 .qa5))), .ask0, .ask0)])]), (5, [(5, [((.askLR .qa5 (.askR .qa6 (.ask1 .qa5))
    (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askR .qa6 (.ask1
    .qa5))), (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.askR .qa6
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), (.askR .qa5 (.ask1 .qa5)), .ask0), ((.askLR .qa5
    (.askR .qa6 (.ask1 .qa5)) (.askR .qa7 (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askLR .qa5 (.ask1
    .qa5) (.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askLR .qa5 (.ask1 .qa5)
    (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askR .qa7 (.askL
    .qa6 (.ask1 .qa5)))), (.askR .qa5 (.ask1 .qa5)), .ask0), ((.askLR .qa5 (.ask1 .qa6) (.askL .qa7
    (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5)))), (.askR .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1
    .qa5)))), (.askR .qa5 (.ask1 .qa5)), .ask0), ((.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa5
    (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askLR .qa5 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.ask1
    .qa5)))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askLR .qa5 (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa6))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askR .qa5 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askR .qa5 (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5)))), .ask0), ((.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.askR .qa5
    (.ask1 .qa5)), .ask0), ((.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa6)), (.ask1 .qa5),
    .ask0), ((.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6))), (.ask1 .qa5), .ask0), ((.askL
    .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askLR .qa5 (.askLL .qa5
    (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)), (.ask1 .qa5), .ask0), ((.askR .qa5 (.ask1 .qa5)),
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5))), (.ask1 .qa5), .ask0), ((.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))), (.ask1
    .qa5), .ask0), ((.askL .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0),
    ((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR
    .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), .ask0), ((.askLR .qa5 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))) (.ask1 .qa5)), (.ask1 .qa5), .ask0), ((.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)),
    (.ask1 .qa5), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askR .qa5 (.ask1 .qa5)), .ask0)]), (6,
    [((.askR .qa6 (.ask1 .qa5)), (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), .ask0),
    ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0),
    ((.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5), .ask0),
    ((.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.askR .qa5 (.ask1 .qa5)), .ask0), ((.askL
    .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))), (.ask1 .qa5), .ask0), ((.askLR .qa6
    (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askLR .qa6 (.askL
    .qa6 (.ask1 .qa5)) (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)),
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askR
    .qa5 (.ask1 .qa5)), .ask0), ((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)),
    .ask0), ((.askLR .qa6 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)), (.ask1 .qa5), .ask0), ((.askR
    .qa6 (.ask1 .qa5)), (.askR .qa5 (.ask1 .qa5)), .ask0)]), (7, [((.askLR .qa7 (.askR .qa5 (.ask1
    .qa5)) (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5), .ask0)])]), (6, [(5, [((.askLR .qa5 (.ask1
    .qa5) (.askLR .qa7 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0),
    ((.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0),
    ((.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa6)), (.askL .qa6 (.ask1 .qa5)), .ask0),
    ((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askL
    .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1
    .qa5)), (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.askL .qa6 (.ask1 .qa5))),
    (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1
    .qa5)), .ask0), ((.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0),
    ((.ask1 .qa5), (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))),
    .ask0), ((.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askL
    .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askR .qa5 (.ask1 .qa5)),
    (.askR .qa6 (.ask1 .qa5)), .ask0)]), (6, [((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa6
    (.ask1 .qa5)), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)),
    .ask0), ((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5)), .ask0)])]), (7,
    [(5, [((.askR .qa5 (.ask1 .qa5)), (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), .ask0),
    ((.askR .qa5 (.ask1 .qa5)), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)), .ask0)])]), (25, [(6,
    [((.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))),
    .ask0), ((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))),
    .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))),
    .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))), .ask0,
    (.ask1 .qa5)), ((.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), .ask0, (.ask1 .qa5)),
    ((.askL .qa5 (.askL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0, (.ask1 .qa5)), ((.askL
    .qa5 (.askL .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))))), .ask0, (.ask1 .qa5)), ((.askL .qa5
    (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0,
    (.ask1 .qa5)), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0, (.ask1 .qa5))]), (6, [((.askL
    .qa6 (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa6
    (.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5))))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL
    .qa5 (.askR .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa6 (.askR .qa5
    (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))),
    .ask0, (.ask1 .qa5)), ((.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0, (.ask1
    .qa5)), ((.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askL .qa5 (.ask1 .qa5))), ((.askL .qa6
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5))]), (7, [((.askL .qa7 (.askLR .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa7
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))), .ask0, (.askL .qa5 (.ask1 .qa5))),
    ((.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), .ask0, (.askL .qa5 (.ask1 .qa5)))])]),
    (5, [(0, [(.ask0, (.askR .qa5 (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6))), (.askL .qa5
    (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))),
    (.ask0, (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5))),
    (.ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)))]), (5, [((.ask1
    .qa5), (.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5)), ((.askL .qa5 (.askR .qa6 (.ask1
    .qa5))), (.ask1 .qa5), (.ask1 .qa5)), ((.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.ask1 .qa5)),
    ((.ask1 .qa5), (.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5))]), (6, [((.askL .qa6 (.askR .qa5 (.ask1
    .qa5))), (.ask1 .qa5), (.ask1 .qa5))]), (15, [((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR
    .qa5 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))),
    (.askL .qa5 (.ask1 .qa5)))]), (5, [((.ask1 .qa5), (.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1
    .qa5)))), (.ask1 .qa5)), ((.ask1 .qa5), (.askR .qa6 (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5)),
    ((.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5))]), (6, [((.askL .qa6 (.askR .qa6 (.askL
    .qa5 (.ask1 .qa5)))), (.ask1 .qa6), (.askR .qa5 (.ask1 .qa5))), ((.askR .qa6 (.ask1 .qa5)),
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)), ((.askL .qa6 (.ask1 .qa5)), (.askL .qa6
    (.ask1 .qa5)), (.ask1 .qa5))]), (7, [((.askL .qa7 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5)), (.ask1 .qa5))])]), (7, [(5, [((.ask1 .qa5), (.askR .qa7 (.askR .qa6 (.ask1 .qa5))),
    (.askR .qa5 (.ask1 .qa5)))])]), (25, [(0, [(.ask0, (.askRR .qa5 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5)))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))), (.askL .qa5 (.ask1 .qa5)))]), (5, [((.askL .qa5 (.ask1 .qa5)), (.askRR .qa5 (.askL
    .qa6 (.ask1 .qa5))), (.ask1 .qa5)), ((.askL .qa5 (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))), (.ask1 .qa5))])]), (26, [(6, [((.askL .qa6 (.askR .qa5 (.ask1 .qa5))), (.askRR .qa6
    (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5))])])]), (6, [(0, [(5, [((.askL .qa5 (.askL .qa5 (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5))))), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5
    (.ask1 .qa5))), .ask0, (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))), ((.askL .qa5
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))),
    ((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), ((.askL
    .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5
    (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa6 (.ask1
    .qa5))), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0,
    (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1
    .qa5)))]), (6, [((.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), .ask0, (.askL .qa6 (.ask1
    .qa5))), ((.askL .qa6 (.ask1 .qa5)), .ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), ((.askL
    .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.askR
    .qa5 (.askLR .qa7 (.ask1 .qa6) (.ask1 .qa5))), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.ask0,
    (.askR .qa5 (.askLR .qa6 (.ask1 .qa6) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))), (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5))), (.ask0, (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1
    .qa5))), (.ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)))]), (5,
    [((.ask1 .qa5), (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6)), (.ask1 .qa6)), ((.askL
    .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askR .qa6 (.ask1 .qa6))), ((.ask1 .qa5), (.askR .qa5 (.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), ((.ask1 .qa5), (.askR .qa5 (.ask1
    .qa5)), (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askL .qa6 (.ask1
    .qa5))), ((.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askR .qa6 (.ask1 .qa5))), ((.ask1 .qa5),
    (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.askL .qa6 (.ask1
    .qa5))), (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5))), ((.askL .qa6 (.askR .qa5 (.ask1 .qa5))),
    (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5)))]), (15, [((.askLL .qa5 (.askLR .qa5 (.askR .qa6 (.ask1
    .qa6)) (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa6 (.ask1 .qa5))), ((.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)))]), (16, [((.askLL .qa6
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa6 (.ask1
    .qa5)))])]), (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1
    .qa5)))]), (5, [((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), (.ask1
    .qa6)), ((.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5
    (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)), (.ask1 .qa6))])]), (7, [(0, [(.ask0, (.askLR .qa7
    (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)))])])]), (7, [(0, [(5,
    [((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askL .qa7 (.askR .qa6 (.ask1 .qa5)))),
    ((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))), ((.askL
    .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), ((.askL .qa5
    (.askL .qa5 (.ask1 .qa5))), .ask0, (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))])]), (5, [(5,
    [((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5), (.askLR .qa7 (.askR .qa6 (.ask1 .qa5))
    (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa6))), ((.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askL .qa7 (.askR .qa6 (.ask1 .qa5)))),
    ((.ask1 .qa5), (.askR .qa5 (.ask1 .qa5)), (.askL .qa7 (.askR .qa6 (.ask1 .qa5)))), ((.ask1
    .qa5), (.askR .qa5 (.ask1 .qa5)), (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))), ((.askL .qa5 (.ask1
    .qa5)), (.ask1 .qa5), (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)),
    (.ask1 .qa5), (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))])]), (6, [(5, [((.askL .qa5 (.ask1 .qa5)),
    (.askL .qa6 (.ask1 .qa5)), (.askL .qa7 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.ask1 .qa5)),
    (.askL .qa6 (.ask1 .qa5)), (.askL .qa7 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), (.ask1 .qa6),
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))])])]), (8, [(5, [(0, [(.ask0, (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))), (.askLR .qa8 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 104 of the quiz tree: `bucketize (chainList leaves104)`. -/
def bleaves104 : QuizBuckets :=
  [(0, [(0, [(5, [((.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))), .ask0, .ask0),
    ((.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))), .ask0, .ask0)])]), (5, [(5,
    [((.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5), .ask0),
    ((.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askR .qa5 (.askR
    .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), .ask0)])]), (6, [(5, [((.askR .qa5 (.ask1
    .qa5)), (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0), ((.askR .qa5 (.askR .qa5
    (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)), .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askLR
    .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa6 (.ask1
    .qa5))), .ask0, (.askL .qa5 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0,
    (.askL .qa5 (.ask1 .qa5)))])]), (5, [(5, [((.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askL .qa5
    (.ask1 .qa5)))])]), (6, [(5, [((.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6))), (.askL .qa6
    (.ask1 .qa5)), (.ask1 .qa5)), ((.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1
    .qa5)), (.ask1 .qa5)), ((.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)), (.askL .qa5 (.ask1
    .qa5)))])])]), (6, [(0, [(5, [((.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0,
    (.askR .qa6 (.ask1 .qa5)))])]), (5, [(5, [((.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)),
    (.ask1 .qa5), (.askR .qa6 (.ask1 .qa6))), ((.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askL .qa6
    (.askL .qa6 (.ask1 .qa5)))), ((.askR .qa5 (.ask1 .qa5)), (.askR .qa5 (.ask1 .qa5)), (.askR .qa6
    (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 105 of the quiz tree: `bucketize (chainList leaves105)`. -/
def bleaves105 : QuizBuckets :=
  [(0, [(6, [(0, [(.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), .ask0),
    (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), .ask0), (.ask0, (.askR .qa6 (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5)))), .ask0), (.ask0, (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1
    .qa5))), .ask0), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))), .ask0)]), (5,
    [((.ask1 .qa5), (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)), .ask0),
    ((.askR .qa5 (.ask1 .qa5)), (.askR .qa6 (.ask1 .qa5)), .ask0)])])]), (5, [(0, [(5, [((.askL .qa5
    (.askL .qa6 (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))),
    .ask0, (.ask1 .qa5))]), (6, [((.askLR .qa6 (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6
    (.ask1 .qa5)))) (.ask1 .qa5)), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))),
    .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0, (.ask1 .qa5))]), (15,
    [((.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5))]), (16, [((.askLL
    .qa6 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)),
    ((.askLL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))), .ask0, (.ask1 .qa5)),
    ((.askLL .qa6 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))), .ask0, (.ask1 .qa5))])]),
    (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5))]), (15, [((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))),
    (.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5))])]), (25, [(0, [(.ask0, (.askRR .qa5 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))), (.ask1 .qa5))]), (5, [((.askL .qa5 (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))), (.ask1 .qa5))]), (6, [((.askL .qa6 (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))), (.ask1 .qa5))])]), (26, [(0, [(.ask0, (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1
    .qa5)) (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askRR .qa6 (.askLR .qa5 (.ask1
    .qa5) (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5))])])]), (6, [(0, [(5, [((.askL .qa5 (.askLR .qa6
    (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa6))), .ask0, (.askL .qa6 (.ask1 .qa5))),
    ((.askL .qa5 (.askLL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))), .ask0, (.askL
    .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0, (.askL .qa6
    (.ask1 .qa5))), ((.askL .qa5 (.askLL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.askL .qa6 (.ask1
    .qa5))), ((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL
    .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL .qa5
    (.askL .qa5 (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1 .qa5)))]), (6, [((.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5)), .ask0, (.ask1 .qa6))]), (15, [((.askLL .qa5 (.askL .qa5 (.askL .qa5
    (.ask1 .qa5)))), .ask0, (.askL .qa6 (.ask1 .qa5)))])]), (25, [(5, [((.askL .qa5 (.ask1 .qa5)),
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 107 of the quiz tree: `bucketize (chainList leaves107)`. -/
def bleaves107 : QuizBuckets :=
  [(5, [(0, [(5, [((.askL .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)),
    ((.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askLR .qa5
    (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0,
    (.ask1 .qa5))]), (6, [((.askL .qa6 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5))))), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), .ask0,
    (.ask1 .qa5)), ((.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)),
    ((.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askLR .qa6
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL .qa5 (.ask1
    .qa5))), .ask0, (.askL .qa5 (.ask1 .qa5)))]), (15, [((.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))), .ask0, (.ask1 .qa5))])]), (5, [(0, [(.ask0, (.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.ask1
    .qa5)), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0,
    (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5))), (.ask1 .qa5))])]), (6, [(0, [(.ask0, (.askR .qa6 (.askLR .qa6 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askLR .qa5
    (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askLR .qa5 (.askR
    .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5))))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))),
    (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))), (.ask1 .qa5)),
    (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa6
    (.askR .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)))])])]), (6, [(0, [(5, [((.askL .qa5 (.askL
    .qa5 (.ask1 .qa5))), .ask0, (.askL .qa6 (.askL .qa6 (.ask1 .qa6)))), ((.askL .qa5 (.askL .qa5
    (.askL .qa6 (.ask1 .qa5)))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.ask1
    .qa5))), .ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.askL .qa5 (.ask1
    .qa5))), .ask0, (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), ((.askL .qa5 (.askL .qa6 (.ask1
    .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0,
    (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1
    .qa5)))]), (6, [((.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), .ask0, (.askR .qa6 (.ask1
    .qa5))), ((.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1 .qa5))), ((.askL
    .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa6 (.askL .qa5
    (.ask1 .qa5))), .ask0, (.askL .qa6 (.ask1 .qa5)))])]), (5, [(0, [(.ask0, (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))), (.askR .qa6 (.askR .qa6 (.ask1 .qa6)))), (.ask0, (.askR .qa5 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))), (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5 (.askR .qa6 (.ask1
    .qa5))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6
    (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)))])]),
    (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), (.askL .qa6 (.ask1
    .qa5))), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1
    .qa5)))), (.ask0, (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5))), (.ask0,
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.askR
    .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 109 of the quiz tree: `bucketize (chainList leaves109)`. -/
def bleaves109 : QuizBuckets :=
  [(0, [(5, [(6, [((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askLR .qa5 (.askR .qa5 (.ask1 .qa5))
    (.ask1 .qa6)), .ask0), ((.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)), (.askL .qa5 (.askR
    .qa5 (.ask1 .qa5))), .ask0), ((.askR .qa6 (.ask1 .qa5)), (.askR .qa5 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5))), .ask0), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))), .ask0), ((.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askR .qa5 (.askL .qa5 (.ask1
    .qa5))), .ask0), ((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)), .ask0),
    ((.askR .qa6 (.ask1 .qa5)), (.askR .qa5 (.askR .qa5 (.ask1 .qa5))), .ask0)])]), (6, [(6,
    [((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa6 (.askR .qa5 (.ask1 .qa5))), .ask0),
    ((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), .ask0),
    ((.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), .ask0)])])]),
    (5, [(0, [(6, [((.askL .qa6 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), .ask0, (.ask1
    .qa5)), ((.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))), .ask0, (.ask1
    .qa5)), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))),
    ((.askL .qa6 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0, (.askL .qa5 (.ask1 .qa5))),
    ((.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0, (.ask1 .qa5)), ((.askL .qa6 (.askL
    .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5))]), (7, [((.askL .qa7 (.askLR .qa5 (.ask1
    .qa5) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), .ask0, (.ask1 .qa5))])]), (5, [(0, [(.ask0,
    (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask0, (.askR .qa5
    (.askR .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askRR .qa5 (.askR
    .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))), (.askL .qa5 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1
    .qa5)))), (.ask1 .qa5), (.ask1 .qa5)), ((.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))),
    (.ask1 .qa5), (.ask1 .qa5)), ((.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)),
    (.ask1 .qa5)), ((.askL .qa6 (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.ask1 .qa5)), ((.askR
    .qa6 (.ask1 .qa5)), (.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5))]), (16, [((.askLL .qa6 (.askR .qa5
    (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)))])]), (6, [(0, [(.ask0,
    (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR
    .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5))), (.ask0, (.askR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.askR
    .qa5 (.askL .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5))])])]), (6, [(0, [(6,
    [((.askL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askL .qa6 (.ask1
    .qa5))), ((.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askL .qa6 (.ask1
    .qa5))), ((.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), .ask0, (.askL .qa6 (.ask1
    .qa5)))])]), (5, [(0, [(.ask0, (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1
    .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.askL
    .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askR .qa5
    (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5))),
    (.askL .qa6 (.ask1 .qa5)))]), (6, [((.askR .qa6 (.ask1 .qa5)), (.askR .qa5 (.ask1 .qa5)), (.askL
    .qa6 (.ask1 .qa5)))]), (15, [((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1
    .qa5)), (.askL .qa6 (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 111 of the quiz tree: `bucketize (chainList leaves111)`. -/
def bleaves111 : QuizBuckets :=
  [(0, [(6, [(0, [(.ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askL .qa6 (.ask1
    .qa5)))), .ask0), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))),
    .ask0), (.ask0, (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))), .ask0),
    (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0), (.ask0,
    (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0)]), (5, [((.askL .qa5
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa6 (.ask1 .qa5)), .ask0), ((.askL .qa5 (.askL
    .qa6 (.ask1 .qa5))), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.ask1 .qa5), (.askLR .qa6
    (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askL .qa5 (.ask1 .qa5)), (.askL
    .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0), ((.ask1 .qa5), (.askR .qa6 (.askL .qa6
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askLR .qa6
    (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askLR .qa6 (.ask1
    .qa5) (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), (.askL .qa6
    (.ask1 .qa5)), .ask0), ((.askL .qa5 (.ask1 .qa5)), (.askL .qa6 (.askL .qa6 (.ask1 .qa5))),
    .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0), ((.ask1
    .qa5), (.askLR .qa6 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))), .ask0), ((.askL .qa5 (.ask1 .qa5)),
    (.askL .qa6 (.ask1 .qa5)), .ask0)]), (6, [((.askR .qa6 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)), .ask0), ((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askL .qa6 (.ask1 .qa5)),
    .ask0), ((.askL .qa6 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0)]), (15,
    [((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)),
    .ask0), ((.askLL .qa5 (.askR .qa5 (.ask1 .qa5))), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)),
    .ask0)])]), (7, [(0, [(.ask0, (.askLR .qa7 (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))), .ask0), (.ask0, (.askLR .qa7 (.ask1 .qa5) (.askR .qa5
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))), .ask0), (.ask0, (.askLR .qa7 (.askR .qa5 (.ask1 .qa5))
    (.askR .qa5 (.ask1 .qa5))), .ask0)]), (5, [((.ask1 .qa5), (.askLR .qa7 (.askR .qa5 (.ask1 .qa5))
    (.askL .qa5 (.ask1 .qa5))), .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askLR .qa5 (.ask1 .qa6)
    (.askL .qa5 (.ask1 .qa6)))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa6 (.ask1
    .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa5 (.askLL .qa5 (.askL .qa5 (.ask1
    .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0,
    (.askR .qa5 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5
    (.ask1 .qa5))), ((.askL .qa6 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5)))]),
    (15, [((.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5))),
    ((.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5)))])]),
    (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), (.ask1
    .qa5)), (.ask0, (.askR .qa6 (.askR .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5))))), (.ask1 .qa5)),
    (.ask0, (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6
    (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa5 (.askL
    .qa5 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1
    .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1
    .qa5))), (.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5))]), (5,
    [((.ask1 .qa5), (.askR .qa6 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5))]), (6, [((.ask1 .qa6),
    (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1 .qa5))), ((.askL .qa6
    (.askL .qa6 (.ask1 .qa5))), (.askL .qa6 (.ask1 .qa5)), (.ask1 .qa5)), ((.askR .qa6 (.ask1
    .qa5)), (.askR .qa6 (.ask1 .qa5)), (.ask1 .qa5))]), (16, [((.askLL .qa6 (.askR .qa5 (.ask1
    .qa5))), (.askR .qa6 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5))])]), (7, [(0, [(.ask0, (.askR
    .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0,
    (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5))),
    (.ask0, (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)))]), (6,
    [((.askR .qa6 (.ask1 .qa5)), (.askR .qa7 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5))])]), (25,
    [(5, [((.askL .qa5 (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1
    .qa5)))])])]), (6, [(0, [(5, [((.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa6))), .ask0,
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), ((.askL .qa5 (.askLR .qa6 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))) (.ask1 .qa6))), .ask0, (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))), ((.askL .qa5
    (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askLL .qa5 (.askL
    .qa5 (.ask1 .qa5)))), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.ask1
    .qa5))), .ask0, (.askR .qa6 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.askL .qa5 (.ask1 .qa5))),
    .ask0, (.askR .qa6 (.ask1 .qa5)))]), (7, [((.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)),
    .ask0, (.askR .qa6 (.ask1 .qa5)))])]), (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa5 (.askL .qa6
    (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa6 (.ask1 .qa5)), (.askL .qa6
    (.askL .qa5 (.ask1 .qa5)))), (.ask0, (.askR .qa6 (.askR .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1
    .qa5)))]), (5, [((.ask1 .qa5), (.askR .qa6 (.askR .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1
    .qa5))), ((.ask1 .qa5), (.askR .qa6 (.askL .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)))])]),
    (25, [(5, [((.ask1 .qa5), (.askRR .qa5 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6)))),
    (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))),
    (.askR .qa6 (.ask1 .qa5)))])]), (26, [(5, [((.ask1 .qa5), (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askL .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)))])])]), (8, [(0, [(5, [((.askL .qa5
    (.askL .qa5 (.ask1 .qa5))), .ask0, (.askLR .qa8 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))))])])])]

/-- The buckets of leaf list 112 of the quiz tree: `bucketize (chainList leaves112)`. -/
def bleaves112 : QuizBuckets :=
  [(5, [(0, [(5, [((.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.askR .qa5 (.ask1
    .qa5))), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askR .qa5 (.askL .qa6 (.ask1
    .qa5)))), ((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL
    .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa5
    (.askL .qa5 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5)))]), (6, [((.askL .qa6 (.askL .qa5
    (.askR .qa6 (.ask1 .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa6 (.askL .qa5 (.askR
    .qa5 (.ask1 .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5))), ((.askL .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5)))])]), (7, [(0, [(.ask0, (.askR .qa7 (.askLR
    .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))), (.ask1 .qa5))])]), (26, [(5,
    [((.askL .qa5 (.ask1 .qa5)), (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1
    .qa5)))])])]), (6, [(0, [(5, [((.askLR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.ask1
    .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))),
    .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0, (.askR .qa6
    (.askR .qa5 (.ask1 .qa5)))), ((.askLR .qa5 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1
    .qa5)), .ask0, (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0,
    (.askR .qa6 (.ask1 .qa5)))])]), (25, [(5, [((.askL .qa5 (.ask1 .qa5)), (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5))), (.askR .qa6 (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 113 of the quiz tree: `bucketize (chainList leaves113)`. -/
def bleaves113 : QuizBuckets :=
  [(5, [(0, [(5, [((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0, (.askR .qa5 (.ask1 .qa5)))]), (6,
    [((.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askR .qa5 (.ask1 .qa5)))])]),
    (5, [(0, [(.ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askL .qa5 (.ask1 .qa5)))])]), (6,
    [(0, [(.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.askL .qa5 (.ask1
    .qa5)))])])])]

/-- The buckets of leaf list 114 of the quiz tree: `bucketize (chainList leaves114)`. -/
def bleaves114 : QuizBuckets :=
  [(0, [(5, [(0, [(.ask0, (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))), .ask0),
    (.ask0, (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))), .ask0)]), (5,
    [((.ask1 .qa5), (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))), .ask0),
    ((.ask1 .qa5), (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))), .ask0),
    ((.askL .qa5 (.ask1 .qa5)), (.askL .qa5 (.askL .qa6 (.ask1 .qa5))), .ask0), ((.askL .qa5 (.ask1
    .qa5)), (.askL .qa5 (.askL .qa5 (.ask1 .qa5))), .ask0)]), (6, [((.askR .qa6 (.ask1 .qa5)),
    (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)), .ask0)])])]), (5, [(5, [(0, [(.ask0,
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0,
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)))]), (5, [((.askL .qa5 (.ask1 .qa5)), (.askL .qa5
    (.ask1 .qa5)), (.ask1 .qa5))]), (6, [((.askR .qa6 (.ask1 .qa6)), (.askLR .qa5 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5)), (.ask1 .qa5)), ((.askL .qa6 (.askL .qa6 (.ask1 .qa5))), (.askL .qa5 (.ask1
    .qa5)), (.ask1 .qa5)), ((.askR .qa6 (.ask1 .qa5)), (.askR .qa5 (.ask1 .qa5)), (.askR .qa5 (.ask1
    .qa5)))])])]), (6, [(5, [(0, [(.ask0, (.askR .qa5 (.ask1 .qa5)), (.askLR .qa6 (.askL .qa5 (.ask1
    .qa5)) (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR .qa6 (.ask1
    .qa5)))]), (5, [((.ask1 .qa5), (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa6))), (.askL .qa6
    (.ask1 .qa5))), ((.ask1 .qa5), (.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.askR .qa6 (.ask1
    .qa5))), ((.askL .qa5 (.ask1 .qa5)), (.ask1 .qa5), (.askR .qa6 (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 115 of the quiz tree: `bucketize (chainList leaves115)`. -/
def bleaves115 : QuizBuckets :=
  [(0, [(5, [(0, [(.ask0, (.askR .qa5 (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))), .ask0),
    (.ask0, (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0)])])]), (5, [(25, [(0,
    [(.ask0, (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))), (.ask1 .qa5))])])])]

/-- The buckets of leaf list 116 of the quiz tree: `bucketize (chainList leaves116)`. -/
def bleaves116 : QuizBuckets :=
  [(0, [(0, [(5, [((.askLR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, .ask0),
    ((.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, .ask0), ((.askL .qa5 (.askL .qa5
    (.askL .qa5 (.ask1 .qa5)))), .ask0, .ask0)]), (6, [((.askL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1
    .qa5)) (.ask1 .qa5))), .ask0, .ask0), ((.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5))))), .ask0, .ask0), ((.askL .qa6 (.askL .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)))),
    .ask0, .ask0), ((.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, .ask0)])]), (5, [(5,
    [((.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0), ((.askL .qa5 (.ask1
    .qa5)), (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0), ((.askL .qa5
    (.askLR .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5))), (.ask1 .qa5), .ask0),
    ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5), .ask0), ((.askL .qa5 (.ask1 .qa5)),
    (.askR .qa5 (.ask1 .qa5)), .ask0), ((.ask1 .qa5), (.askR .qa5 (.askR .qa5 (.ask1 .qa5))),
    .ask0)]), (6, [((.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)), (.askL .qa5 (.ask1 .qa5)),
    .ask0)])]), (6, [(5, [((.askR .qa5 (.ask1 .qa5)), (.askR .qa6 (.askR .qa5 (.ask1 .qa5))),
    .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.ask1
    .qa5))]), (16, [((.askLL .qa6 (.askLR .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.askL .qa6
    (.ask1 .qa5)))), .ask0, (.ask1 .qa5))])]), (5, [(0, [(.ask0, (.askR .qa5 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))),
    (.ask1 .qa5)), (.ask0, (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5))])]),
    (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask1
    .qa5)), (.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))), (.ask1 .qa5)),
    (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5)),
    (.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa6
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5))]), (5, [((.ask1 .qa5), (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))), (.ask1 .qa5))])]), (25, [(0, [(.ask0, (.askRR .qa5 (.askR .qa5 (.askR .qa5
    (.askR .qa5 (.ask1 .qa5))))), (.ask1 .qa5))])])]), (6, [(5, [(0, [(.ask0, (.askR .qa5 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5))), (.ask0, (.askR .qa5 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5)))), (.askR .qa6 (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 117 of the quiz tree: `bucketize (chainList leaves117)`. -/
def bleaves117 : QuizBuckets :=
  [(0, [(0, [(5, [((.askLR .qa5 (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5)),
    .ask0, .ask0), ((.askLR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)), .ask0,
    .ask0), ((.askLR .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, .ask0),
    ((.askLR .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, .ask0)]), (6,
    [((.askLR .qa6 (.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.ask1 .qa5)), .ask0, .ask0),
    ((.askLR .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, .ask0)])]), (5, [(5,
    [((.askR .qa5 (.ask1 .qa5)), (.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), .ask0),
    ((.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa6)), (.ask1 .qa5), .ask0),
    ((.askR .qa5 (.ask1 .qa5)), (.askR .qa5 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0),
    ((.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))), (.ask1 .qa5), .ask0),
    ((.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5), .ask0),
    ((.askLR .qa5 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)), (.ask1 .qa5), .ask0),
    ((.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), .ask0),
    ((.askR .qa5 (.ask1 .qa5)), (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), .ask0), ((.askLR .qa5 (.askL
    .qa5 (.ask1 .qa5)) (.ask1 .qa5)), (.ask1 .qa5), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askR .qa5
    (.askR .qa5 (.ask1 .qa5))), .ask0)]), (6, [((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askR .qa5
    (.ask1 .qa5)), .ask0)])]), (6, [(5, [((.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))),
    (.askR .qa6 (.ask1 .qa5)), .ask0), ((.askL .qa5 (.ask1 .qa5)), (.askLR .qa6 (.askL .qa5 (.ask1
    .qa5)) (.ask1 .qa5)), .ask0), ((.askR .qa5 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.askR .qa5
    (.ask1 .qa5))), .ask0), ((.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)), (.askL .qa6
    (.ask1 .qa5)), .ask0)]), (6, [((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5)), .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askL .qa5 (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5))))), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa5 (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))))), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5))
    (.ask1 .qa5))), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))),
    .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.ask1
    .qa5))])]), (5, [(5, [((.askL .qa5 (.ask1 .qa5)), (.askR .qa5 (.askL .qa6 (.ask1 .qa5))), (.ask1
    .qa5)), ((.askL .qa5 (.askR .qa6 (.ask1 .qa5))), (.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5)),
    ((.ask1 .qa5), (.askR .qa5 (.askR .qa6 (.ask1 .qa5))), (.ask1 .qa5)), ((.askL .qa5 (.ask1
    .qa5)), (.askR .qa5 (.ask1 .qa5)), (.ask1 .qa5)), ((.ask1 .qa5), (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))), (.ask1 .qa5))])]), (6, [(0, [(.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))), (.askL .qa5 (.ask1 .qa5)))]), (5, [((.ask1 .qa5), (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))), (.ask1 .qa5))])])]), (6, [(5, [(5, [((.askL .qa5 (.askL .qa6 (.ask1 .qa5))), (.ask1
    .qa5), (.askR .qa6 (.ask1 .qa5))), ((.askL .qa5 (.ask1 .qa5)), (.askR .qa5 (.ask1 .qa5)), (.askR
    .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.askR .qa6 (.ask1
    .qa5)))]), (6, [((.askL .qa6 (.askL .qa5 (.ask1 .qa5))), (.ask1 .qa5), (.askL .qa6 (.ask1
    .qa5)))])]), (6, [(5, [((.askL .qa5 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)),
    (.ask1 .qa6))])])])]

/-- The buckets of leaf list 118 of the quiz tree: `bucketize (chainList leaves118)`. -/
def bleaves118 : QuizBuckets :=
  [(0, [(5, [(5, [((.askR .qa5 (.askR .qa5 (.ask1 .qa5))), (.askR .qa5 (.askR .qa6 (.ask1 .qa5))),
    .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.askL
    .qa5 (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 119 of the quiz tree: `bucketize (chainList leaves119)`. -/
def bleaves119 : QuizBuckets :=
  [(0, [(6, [(0, [(.ask0, (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))), .ask0),
    (.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), .ask0), (.ask0, (.askR
    .qa6 (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)))), .ask0), (.ask0, (.askR .qa6 (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5)))), .ask0)]), (5, [((.askR .qa5 (.ask1 .qa5)), (.askLR .qa6 (.ask1
    .qa5) (.askR .qa6 (.ask1 .qa5))), .ask0)])])]), (5, [(0, [(5, [((.askL .qa5 (.askL .qa5 (.askL
    .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0,
    (.ask1 .qa5))]), (6, [((.askL .qa6 (.askL .qa5 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))))), .ask0,
    (.ask1 .qa5)), ((.askLR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)), .ask0, (.ask1
    .qa5)), ((.askL .qa6 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)), ((.askL .qa6
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5))]), (15, [((.askLL .qa5 (.askL .qa5
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))), .ask0, (.ask1 .qa5))])]), (26, [(0, [(.ask0, (.askRR
    .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))), (.ask1
    .qa5))])])]), (6, [(0, [(5, [((.askL .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.askL
    .qa6 (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.askL .qa6
    (.ask1 .qa5))), ((.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askL .qa6 (.ask1
    .qa5)))])])])]

/-- The buckets of leaf list 120 of the quiz tree: `bucketize (chainList leaves120)`. -/
def bleaves120 : QuizBuckets :=
  [(5, [(0, [(5, [((.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))), .ask0, (.ask1 .qa5)),
    ((.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.ask1 .qa5))]), (6, [((.askL .qa6
    (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))), .ask0, (.ask1 .qa5))])]), (5, [(0,
    [(.ask0, (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))), (.ask1 .qa5)), (.ask0, (.askR .qa5
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))), (.ask1 .qa5))])]), (6, [(0, [(.ask0, (.askR .qa6 (.askR
    .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))), (.ask1 .qa5))])])])]

/-- The buckets of leaf list 121 of the quiz tree: `bucketize (chainList leaves121)`. -/
def bleaves121 : QuizBuckets :=
  [(0, [(6, [(0, [(.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))))), .ask0), (.ask0, (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))),
    .ask0)]), (5, [((.askL .qa5 (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), .ask0)]),
    (6, [((.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)), (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)),
    .ask0)])])]), (5, [(0, [(6, [((.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), .ask0, (.askR
    .qa5 (.ask1 .qa5)))])])]), (6, [(6, [(5, [((.ask1 .qa5), (.askR .qa6 (.askR .qa5 (.ask1 .qa5))),
    (.askR .qa6 (.ask1 .qa5)))])])])]

/-- The buckets of leaf list 122 of the quiz tree: `bucketize (chainList leaves122)`. -/
def bleaves122 : QuizBuckets :=
  [(0, [(5, [(0, [(.ask0, (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))),
    .ask0)])])])]

/-- The buckets of leaf list 123 of the quiz tree: `bucketize (chainList leaves123)`. -/
def bleaves123 : QuizBuckets :=
  [(0, [(0, [(5, [((.askL .qa5 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), .ask0, .ask0),
    ((.askL .qa5 (.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))), .ask0, .ask0), ((.askL .qa5
    (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))), .ask0, .ask0)]), (6, [((.askL .qa6 (.askLR
    .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5))), .ask0, .ask0), ((.askL .qa6 (.askL
    .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))), .ask0, .ask0)])]), (5, [(5, [((.askLR .qa5 (.askL
    .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)), (.ask1 .qa5), .ask0), ((.ask1 .qa5), (.askR .qa5
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), .ask0), ((.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1
    .qa5)))), (.ask1 .qa5), .ask0), ((.askL .qa5 (.ask1 .qa5)), (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))), .ask0), ((.ask1 .qa5), (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))),
    .ask0)])])]), (5, [(6, [(0, [(.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))))), (.ask1 .qa5))]), (5, [((.askL .qa5 (.ask1 .qa5)), (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))), (.ask1 .qa5))])])])]

/-- The buckets of leaf list 124 of the quiz tree: `bucketize (chainList leaves124)`. -/
def bleaves124 : QuizBuckets :=
  [(0, [(5, [(5, [((.askLR .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)), (.ask1 .qa5),
    .ask0), ((.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)), (.askR .qa5 (.askR .qa5 (.ask1 .qa5))),
    .ask0)])])]), (5, [(5, [(5, [((.askL .qa5 (.ask1 .qa5)), (.askR .qa5 (.askR .qa5 (.ask1 .qa5))),
    (.ask1 .qa5)), ((.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))), (.ask1 .qa5), (.ask1
    .qa5))])])])]

/-- The buckets of leaf list 125 of the quiz tree: `bucketize (chainList leaves125)`. -/
def bleaves125 : QuizBuckets :=
  [(0, [(6, [(0, [(.ask0, (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))))), .ask0), (.ask0, (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))),
    .ask0)])])]), (5, [(0, [(6, [((.askL .qa6 (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))),
    .ask0, (.ask1 .qa5))])])])]

/-- The buckets of leaf list 126 of the quiz tree: `bucketize (chainList leaves126)`. -/
def bleaves126 : QuizBuckets :=
  [(0, [(5, [(0, [(.ask0, (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))))), .ask0)])])])]

/-- The bucketed quiz tree: `tree` with each leaf list `leavesN` replaced by
`chain bleavesN`; it equals `toB tree` (`btree_eq`). -/
def btree : BTree :=
  (.hubNode (.node (.node (.node (.chain bleaves0) (.chain bleaves1) (.chain bleaves2) (.chain
    bleaves3)) (.node (.chain bleaves4) (.chain bleaves5) (.chain bleaves7) (.chain bleaves9))
    (.node (.chain bleaves10) (.chain bleaves12) (.chain bleaves18) (.chain bleaves23)) (.node
    (.chain bleaves24) (.chain bleaves25) (.chain bleaves27) (.chain bleaves28))) (.node (.node
    (.chain bleaves29) (.chain bleaves30) (.chain bleaves32) (.chain bleaves33)) (.node (.chain
    bleaves34) (.chain bleaves35) (.chain bleaves37) (.chain bleaves39)) (.node (.chain bleaves41)
    (.chain bleaves43) (.chain bleaves47) (.chain bleaves49)) (.node (.chain bleaves51) (.chain
    bleaves53) (.chain bleaves54) .nil)) (.node (.node (.chain bleaves55) (.chain bleaves57) (.chain
    bleaves63) (.chain bleaves65)) (.node (.chain bleaves67) (.chain bleaves69) (.chain bleaves73)
    (.chain bleaves74)) (.node (.chain bleaves80) (.chain bleaves84) (.chain bleaves86) (.chain
    bleaves87)) (.node (.chain bleaves92) (.chain bleaves94) (.chain bleaves95) .nil)) (.node (.node
    (.chain bleaves96) (.chain bleaves98) (.chain bleaves103) (.chain bleaves104)) (.node (.chain
    bleaves105) (.chain bleaves107) (.chain bleaves109) .nil) (.node (.chain bleaves111) (.chain
    bleaves112) (.chain bleaves113) .nil) (.node (.chain bleaves114) .nil .nil .nil))) (.node (.node
    (.chain bleaves115) (.chain bleaves116) (.chain bleaves117) (.chain bleaves118)) (.node (.chain
    bleaves119) (.chain bleaves120) .nil .nil) (.node (.chain bleaves121) .nil .nil .nil) (.node
    .nil .nil .nil .nil)) (.node (.node (.chain bleaves122) (.chain bleaves123) (.chain bleaves124)
    .nil) (.node (.chain bleaves125) .nil .nil .nil) (.node .nil .nil .nil .nil) (.node .nil .nil
    .nil .nil)) (.node (.node (.chain bleaves126) .nil .nil .nil) (.node .nil .nil .nil .nil) (.node
    .nil .nil .nil .nil) (.node .nil .nil .nil .nil)))

/-- Chunk `k` of the configurations: `(theConfigs.drop (32 * k)).take 32`. -/
def configChunk (k : ℕ) : List Config := (theConfigs.drop (32 * k)).take 32

/-- The quizzes of `configChunk 0`. -/
def quizzes0 : List Quiz :=
  [(.mk (.askR .qa5 .ask0) (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR .qa6 .ask0) (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5)))), (.mk (.askR .qa6 .ask0) (.askR .qa5 (.askLR .qa5 (.ask1 .qa5)
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1
    .qa5))), (.mk (.askR .qa6 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)))), (.mk
    (.askR .qa6 .ask0) (.askR .qa6 (.askLR .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1
    .qa5)))), (.mk (.askR .qa6 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), (.mk
    (.askR .qa6 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.mk
    (.askR .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))),
    (.mk (.askR .qa6 .ask0) (.askR .qa6 (.askLR .qa5 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1
    .qa5)))), (.mk (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5)))))), (.mk (.askR .qa6 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6))
    (.ask1 .qa5)))), (.mk (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.askR .qa6 (.ask1
    .qa5))))), (.mk (.askR .qa6 .ask0) (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5)))), (.mk (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.askRR .qa6 (.askL .qa5
    (.ask1 .qa5)))))), (.mk (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.askR .qa6 (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL
    .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa6 .ask0) (.askR .qa6 (.askLR
    .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)))), (.mk (.askR .qa6 (.askL .qa5
    (.ask1 .qa5))) (.askR .qa6 (.askL .qa6 (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR
    .qa6 .ask0) (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)))),
    (.mk (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))))))), (.mk (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.askR .qa6 (.askLL
    .qa6 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa7 .ask0) (.askR .qa5 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa5
    (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1
    .qa5))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1
    .qa5))))), (.mk (.askR .qa7 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askL .qa5
    (.ask1 .qa5)))), (.mk (.askR .qa7 (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))) (.askR
    .qa6 (.ask1 .qa5))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa5 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa5
    (.ask1 .qa5) (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa7 .ask0)
    (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))))]

theorem configChunk_0 : (configChunk 0).map cfquiz = quizzes0 := by
  decide +kernel

/-- The quizzes of `configChunk 1`. -/
def quizzes1 : List Quiz :=
  [(.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR
    .qa7 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7
    .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5))), (.mk (.askR .qa7 (.ask1
    .qa5)) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), (.mk (.askR .qa7 .ask0) (.askR
    .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7
    (.askLL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))), (.mk (.askR
    .qa7 (.askLL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.mk
    (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa5 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa5 (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5)))))) (.askR .qa6 (.ask1 .qa5))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6
    (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa6
    (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR
    .qa7 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL
    .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1
    .qa5)) (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa7 (.ask1 .qa5))
    (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askLR .qa5 (.askR .qa6
    (.ask1 .qa6)) (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR
    .qa6 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.ask1 .qa5))
    (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.mk (.askR .qa7 .ask0)
    (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR
    .qa7 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))))), (.mk
    (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1
    .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askR
    .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6
    (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa5
    (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa6
    (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.ask1
    .qa5)) (.askR .qa6 (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7
    .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))))), (.mk
    (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askL .qa6 (.ask1
    .qa5)))))), (.mk (.askR .qa7 (.askRR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6 (.askR .qa5
    (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.askL
    .qa6 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR
    .qa5 (.askR .qa6 (.ask1 .qa5)) (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))))))]

theorem configChunk_1 : (configChunk 1).map cfquiz = quizzes1 := by
  decide +kernel

/-- The quizzes of `configChunk 2`. -/
def quizzes2 : List Quiz :=
  [(.mk (.askR .qa7 (.askLL .qa5 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))))) (.askR .qa6 (.askL .qa5
    (.ask1 .qa5)))), (.mk (.askR .qa7 (.askLL .qa5 (.askL .qa6 (.askR .qa5 (.ask1 .qa5))))) (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6
    (.askR .qa6 (.askL .qa6 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa7 (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askLR .qa6 (.ask1
    .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa7 (.askLL .qa6 (.askR .qa5
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))))) (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR
    .qa7 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askLR
    .qa6 (.ask1 .qa5) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa7 (.ask1 .qa5))
    (.askR .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0)
    (.askR .qa6 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR
    .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))),
    (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR
    .qa5 (.askL .qa6 (.ask1 .qa6)))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1
    .qa6) (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR
    .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))))), (.mk
    (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askL .qa6 (.askL .qa5
    (.ask1 .qa5))))))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.askL .qa6 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR
    .qa6 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askRR .qa5 (.askR .qa6 (.ask1 .qa5)))))), (.mk
    (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askL .qa6
    (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6 (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa6
    (.askLR .qa5 (.askLL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5))))),
    (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.askR .qa6 (.askL .qa6 (.askRR .qa6
    (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5)
    (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0)
    (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1
    .qa5))))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa6 (.askR .qa5 (.askR .qa6 (.askR .qa6
    (.askR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))))))), (.mk (.askR .qa7 .ask0) (.askR .qa6
    (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5
    (.ask1 .qa5))))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.askR .qa6
    (.ask1 .qa5))) (.askR .qa5 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa7 .ask0)
    (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR
    .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa6
    (.askR .qa6 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))))]

theorem configChunk_2 : (configChunk 2).map cfquiz = quizzes2 := by
  decide +kernel

/-- The quizzes of `configChunk 3`. -/
def quizzes3 : List Quiz :=
  [(.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa6))) (.ask1 .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.ask1 .qa5))
    (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR
    .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1
    .qa5) (.askR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa7 .ask0) (.askR
    .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))))), (.mk
    (.askR .qa7 .ask0) (.askR .qa6 (.askR .qa5 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6
    (.askL .qa6 (.ask1 .qa6))))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))) (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0)
    (.askR .qa6 (.askR .qa6 (.askLR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.askRR .qa6 (.askL
    .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5))) (.askR .qa5 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa7
    .ask0) (.askR .qa6 (.askR .qa5 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6
    (.ask1 .qa6))))))), (.mk (.askR .qa7 .ask0) (.askR .qa6 (.askLR .qa6 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askR .qa5 (.ask1
    .qa5))) (.askR .qa7 (.askR .qa5 (.ask1 .qa5)))), (.mk (.askR .qa7 (.askLR .qa5 (.ask1 .qa5)
    (.ask1 .qa5))) (.askR .qa7 (.ask1 .qa5))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5
    (.askL .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa5 (.askRR
    .qa5 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa5 (.ask1 .qa5)))), (.mk (.askR .qa7
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)))), (.mk (.askR .qa7 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7
    (.ask1 .qa5))), (.mk (.askR .qa7 (.askR .qa5 (.ask1 .qa5))) (.askR .qa7 (.askR .qa5 (.askL .qa6
    (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5))
    (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR
    .qa7 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))) (.askR .qa7 (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7 (.askLR .qa5 (.ask1 .qa5)
    (.ask1 .qa5))) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7 (.askL .qa5 (.askR
    .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7 (.askLR .qa5
    (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.ask1 .qa5))), (.mk (.askR .qa7 (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa5 (.ask1 .qa5)))), (.mk (.askR .qa7
    .ask0) (.askR .qa7 (.askLR .qa6 (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1
    .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askLL .qa5 (.askL .qa6 (.ask1
    .qa5))) (.askR .qa5 (.ask1 .qa5)))))]

theorem configChunk_3 : (configChunk 3).map cfquiz = quizzes3 := by
  decide +kernel

/-- The quizzes of `configChunk 4`. -/
def quizzes4 : List Quiz :=
  [(.mk (.askR .qa7 (.askR .qa5 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa5
    (.ask1 .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5)))) (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7
    (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))))) (.askR .qa7 (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR
    .qa5 (.askL .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askLR .qa5 (.ask1 .qa5) (.ask1
    .qa5))))), (.mk (.askR .qa7 (.askLR .qa5 (.ask1 .qa6) (.askL .qa6 (.ask1 .qa5)))) (.askR .qa7
    (.ask1 .qa5))), (.mk (.askR .qa7 (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.askR
    .qa7 (.ask1 .qa5))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.askR .qa6 (.ask1
    .qa5)) (.ask1 .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa5 (.ask1
    .qa5)) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))
    (.askR .qa7 (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7 (.askL .qa5 (.askR .qa6 (.ask1
    .qa5)))) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR
    .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa6
    (.ask1 .qa5))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), (.mk (.askR .qa7 (.ask1
    .qa5)) (.askR .qa7 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.mk (.askR .qa7
    (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR
    .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6 (.ask1 .qa5)))), (.mk
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askL .qa6 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5)))))), (.mk (.askR .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6
    (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR
    .qa7 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askLR
    .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) (.askR .qa7 (.ask1 .qa5))), (.mk
    (.askR .qa7 (.askR .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa5 (.ask1
    .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askLL .qa5 (.askL .qa6 (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa5
    (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)))), (.mk (.askR .qa7 (.askL .qa5 (.ask1
    .qa5))) (.askR .qa7 (.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7
    (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askL .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))))),
    (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.askR .qa6
    (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa5 (.askR .qa6
    (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5
    (.askL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL
    .qa6 (.ask1 .qa5))) (.askR .qa7 (.askL .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))))), (.mk
    (.askR .qa7 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5)))))]

theorem configChunk_4 : (configChunk 4).map cfquiz = quizzes4 := by
  decide +kernel

/-- The quizzes of `configChunk 5`. -/
def quizzes5 : List Quiz :=
  [(.mk (.askR .qa7 (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askR
    .qa7 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askRR .qa5
    (.askL .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))))),
    (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askLL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa5
    (.askLL .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5)))), (.mk (.askR .qa7 (.ask1
    .qa5)) (.askR .qa7 (.askLR .qa5 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1
    .qa5))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.askLL .qa5 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR
    .qa7 (.askLR .qa6 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)))), (.mk (.askR .qa7
    (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR .qa5 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.ask1 .qa5)))), (.mk (.askR .qa7 (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askLR
    .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR
    .qa7 (.askLR .qa6 (.askLR .qa6 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.askR
    .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askLR .qa5 (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7
    (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))) (.askR .qa7 (.askR .qa5
    (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askRR .qa5 (.askR .qa5 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5)))))) (.askR .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0)
    (.askR .qa7 (.askLR .qa5 (.askLR .qa6 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))
    (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa6
    (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))))), (.mk
    (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askLL .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5
    (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7
    (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.ask1
    .qa5)) (.askR .qa7 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)))), (.mk
    (.askR .qa7 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6 (.askR .qa6 (.ask1
    .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa6 (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))))) (.askR .qa7 (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7 (.askR .qa6 (.ask1
    .qa5))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7
    (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))))),
    (.mk (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))
    (.askR .qa7 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7
    (.askLR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR
    .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) (.ask1 .qa5)))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askL
    .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askR .qa6 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa6 (.ask1 .qa5))))]

theorem configChunk_5 : (configChunk 5).map cfquiz = quizzes5 := by
  decide +kernel

/-- The quizzes of `configChunk 6`. -/
def quizzes6 : List Quiz :=
  [(.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5))) (.askR
    .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))))
    (.askR .qa7 (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR
    .qa7 (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askL .qa5 (.ask1
    .qa5))) (.askR .qa7 (.askL .qa6 (.askL .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7
    .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1
    .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.askR .qa6 (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa5
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR
    .qa7 (.askL .qa6 (.ask1 .qa5))) (.askR .qa7 (.askL .qa6 (.askR .qa6 (.askL .qa5 (.ask1
    .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askLR
    .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6))))), (.mk (.askR .qa7 (.askRR .qa6 (.askL .qa6
    (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR
    .qa7 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6 (.askL .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askR .qa7 (.askL
    .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7
    (.askLR .qa5 (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))) (.ask1 .qa5)))), (.mk (.askR
    .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.askLL .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5)))) (.askR
    .qa7 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))
    (.askR .qa7 (.askL .qa5 (.askL .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR
    .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))))
    (.askR .qa7 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5)))) (.askR .qa7 (.askL .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))))), (.mk (.askR
    .qa7 (.askRR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa7 (.askLR .qa5 (.ask1
    .qa5) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askRR .qa5 (.askR .qa5 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5)))))) (.askR .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR
    .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askLR .qa6 (.askLL .qa5 (.askR .qa6 (.ask1 .qa5)))
    (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askRR .qa6 (.askL .qa6 (.ask1
    .qa5)))) (.askR .qa7 (.askLR .qa6 (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))), (.mk
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR .qa5 (.askLL .qa6 (.askR .qa6 (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)))), (.mk (.askR .qa7 (.askR .qa6 (.askR
    .qa6 (.askR .qa6 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7
    (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))))) (.askR .qa7 (.askR .qa6
    (.ask1 .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa6 (.askL .qa6
    (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7
    (.askLR .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))),
    (.mk (.askR .qa7 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7
    (.askL .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askR
    .qa7 (.askLR .qa6 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))))]

theorem configChunk_6 : (configChunk 6).map cfquiz = quizzes6 := by
  decide +kernel

/-- The quizzes of `configChunk 7`. -/
def quizzes7 : List Quiz :=
  [(.mk (.askR .qa7 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askL .qa6 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5)))) (.askR .qa7 (.askL .qa6 (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa6
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))),
    (.mk (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askR .qa7 (.askL .qa6 (.askR .qa6
    (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.askL
    .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa6
    (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))),
    (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa6 (.askL .qa6 (.askR .qa5 (.ask1
    .qa5)))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))
    (.askR .qa7 (.askL .qa6 (.askR .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askR .qa6
    (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))),
    (.mk (.askR .qa7 (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0)
    (.askR .qa7 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL
    .qa6 (.ask1 .qa5)))))))), (.mk (.askR .qa7 (.askLR .qa6 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6
    (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askLR
    .qa6 (.askL .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askRR .qa6 (.askL .qa5 (.ask1
    .qa5))))) (.askR .qa7 (.ask1 .qa6))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askLL
    .qa6 (.askLR .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askR .qa5 (.ask1
    .qa5)))))), (.mk (.askR .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6
    (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa7 (.askR .qa6 (.askR
    .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.askL .qa6
    (.ask1 .qa6)))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa5 (.ask1 .qa5))) (.askR
    .qa7 (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)))), (.mk (.askR .qa7 (.askL .qa5
    (.ask1 .qa5))) (.askR .qa7 (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR
    .qa7 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))) (.askR .qa7 (.askR .qa5 (.ask1
    .qa5)))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askL .qa7 (.askR .qa5
    (.askL .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa7
    (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa5 (.askR
    .qa7 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa5 (.ask1 .qa5)))), (.mk (.askR .qa7
    .ask0) (.askR .qa7 (.askLR .qa5 (.askLL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.askR
    .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa5 (.askL .qa7 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5))))) (.askR .qa7 (.ask1 .qa5))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa6)) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0)
    (.askR .qa7 (.askLR .qa6 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))),
    (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa7 (.askR .qa5 (.ask1 .qa5)) (.askR .qa6
    (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa6 (.ask1 .qa5))) (.askR .qa7 (.askL .qa7 (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa7
    (.askR .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR
    .qa7 (.askLR .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))))]

theorem configChunk_7 : (configChunk 7).map cfquiz = quizzes7 := by
  decide +kernel

/-- The quizzes of `configChunk 8`. -/
def quizzes8 : List Quiz :=
  [(.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askR
    .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askLR .qa5 (.ask1 .qa6) (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5)))) (.askR .qa7 (.ask1 .qa5))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR
    .qa7 (.askL .qa6 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR
    .qa7 .ask0) (.askR .qa7 (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.askR .qa5 (.askL .qa6 (.ask1
    .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa7 (.askR .qa5 (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL
    .qa7 (.askR .qa5 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa5
    (.ask1 .qa5))) (.askR .qa7 (.askL .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR
    .qa7 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa6 (.ask1
    .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa7 (.askR .qa6 (.ask1
    .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))
    (.askR .qa7 (.askL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askLR
    .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))))) (.askR .qa7 (.ask1
    .qa5))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa5 (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askRR .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5)))) (.askR .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7
    (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askL .qa7 (.askR .qa5 (.askL .qa5 (.ask1
    .qa5)))))), (.mk (.askR .qa7 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7
    (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6
    (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR
    .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askL .qa6 (.askL .qa5 (.askL .qa7 (.askR .qa5
    (.ask1 .qa5))))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa7 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7
    (.askLR .qa6 (.askL .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5))))),
    (.mk (.askR .qa7 (.askRR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))) (.askR
    .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5
    (.askLL .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) (.askR .qa5 (.ask1
    .qa5))))), (.mk (.askR .qa7 (.askR .qa5 (.ask1 .qa5))) (.askR .qa7 (.askR .qa7 (.askLR .qa5
    (.askLL .qa5 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa5 (.ask1
    .qa5))) (.askR .qa7 (.askLR .qa6 (.askLL .qa7 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.ask1
    .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5)) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askR .qa7 (.askL .qa7 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5)))))), (.mk (.askR .qa7 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askL .qa7
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askLR .qa5 (.ask1 .qa6) (.askLR
    .qa7 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))) (.askR .qa7 (.ask1 .qa5))), (.mk (.askR .qa7
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))))) (.askR .qa7
    (.ask1 .qa5))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.askL .qa7 (.askR .qa5
    (.askR .qa6 (.ask1 .qa5)))) (.ask1 .qa5)))), (.mk (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5))) (.askR .qa7 (.askL .qa7 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))))]

theorem configChunk_8 : (configChunk 8).map cfquiz = quizzes8 := by
  decide +kernel

/-- The quizzes of `configChunk 9`. -/
def quizzes9 : List Quiz :=
  [(.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa7 (.askLR .qa5
    (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0)
    (.askR .qa7 (.askLR .qa6 (.askL .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))) (.askR .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa6 (.ask1 .qa5))) (.askR .qa7 (.askL .qa7 (.askR
    .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR
    .qa6 (.askL .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.askR .qa6 (.ask1 .qa5))))), (.mk
    (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6
    (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa6
    (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askR
    .qa6 (.askR .qa7 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))))) (.askR .qa7 (.askR .qa6 (.ask1
    .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa7 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5))) (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askR .qa5 (.askR .qa7
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))))) (.askR .qa7 (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR
    .qa7 (.askR .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa5 (.askL .qa6
    (.ask1 .qa5))))), (.mk (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa7 (.askL .qa6 (.ask1
    .qa5))))) (.askR .qa7 (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR
    .qa6 (.askL .qa7 (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5))))), (.mk
    (.askR .qa7 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askL .qa6 (.askR .qa7 (.askL
    .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa6 (.askR
    .qa7 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR
    .qa7 (.askLR .qa5 (.askL .qa5 (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1
    .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa5 (.askLR .qa7 (.ask1
    .qa5) (.ask1 .qa5))) (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askR .qa5
    (.askR .qa6 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))))) (.askR .qa7 (.askR .qa5 (.askL .qa6
    (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa5 (.askLL .qa7 (.askR .qa5
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5))))), (.mk
    (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5)) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askR .qa6 (.askR .qa7
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))))) (.askR .qa7 (.askR .qa6 (.ask1
    .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askL
    .qa6 (.ask1 .qa5))) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.askR .qa6
    (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5)))))) (.askR .qa7 (.askR .qa6
    (.ask1 .qa5)))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askLR .qa5 (.askR .qa7
    (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 (.askLR
    .qa6 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa6 (.askR .qa6
    (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa6
    (.askL .qa7 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))))) (.askR .qa5 (.ask1 .qa5))))),
    (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa7 (.askLR .qa6 (.ask1 .qa5) (.askLR .qa5 (.ask1
    .qa5) (.askL .qa6 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa7 .ask0) (.askR
    .qa7 (.askLR .qa6 (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))) (.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.ask1 .qa5))))), (.mk (.askR .qa7 (.askL .qa6 (.ask1 .qa5))) (.askR .qa7 (.askLR
    .qa7 (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1
    .qa5))))), (.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askL .qa7 (.askLR .qa7
    (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa7 (.ask1 .qa5)) (.askR .qa7 (.askLR
    .qa7 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5)))), (.mk (.askR .qa7
    (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askL .qa7 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1
    .qa5)))))))]

theorem configChunk_9 : (configChunk 9).map cfquiz = quizzes9 := by
  decide +kernel

/-- The quizzes of `configChunk 10`. -/
def quizzes10 : List Quiz :=
  [(.mk (.askR .qa7 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askL .qa7 (.askR .qa5 (.askL .qa7
    (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa7 .ask0) (.askR .qa7 (.askLR .qa7 (.askLR .qa7
    (.ask1 .qa5) (.ask1 .qa5)) (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR
    .qa7 .ask0) (.askR .qa7 (.askLR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1
    .qa5))) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0) (.askR .qa5 (.askR .qa5 (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa5 (.askR .qa5 (.askR .qa5
    (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa8 (.askLL .qa5 (.askL .qa5 (.askL
    .qa5 (.ask1 .qa5))))) (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR .qa8 (.askL .qa5
    (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.ask1 .qa5))), (.mk (.askR .qa8 (.askL .qa5 (.ask1
    .qa5))) (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR
    .qa5 (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askL .qa5
    (.askLL .qa5 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa6 (.ask1 .qa5))), (.mk (.askR .qa8 (.askLL
    .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.mk
    (.askR .qa8 (.askL .qa5 (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))))) (.askR .qa6
    (.ask1 .qa5))), (.mk (.askR .qa8 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askLR
    .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa6 (.ask1
    .qa5)))) (.askR .qa6 (.ask1 .qa5))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1
    .qa5) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askR .qa5 (.ask1 .qa5)))
    (.askR .qa6 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0) (.askR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.ask1
    .qa5)) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8
    (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))))), (.mk (.askR
    .qa8 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))),
    (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa6 (.ask1
    .qa5))), (.mk (.askR .qa8 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askR .qa6
    (.ask1 .qa5)))), (.mk (.askR .qa8 (.askLL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))) (.askR
    .qa6 (.askL .qa6 (.ask1 .qa5)))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6
    (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR
    .qa8 (.askLL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa6 (.askL .qa5 (.ask1
    .qa5)))), (.mk (.askR .qa8 (.askL .qa5 (.askLL .qa5 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa6
    (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6
    (.ask1 .qa5)) (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa8 .ask0)
    (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askR .qa5 (.ask1
    .qa5))))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR
    .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa8 (.askLL .qa6 (.askLR .qa5
    (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)))) (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR
    .qa8 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR
    .qa5 (.ask1 .qa5)))))))]

theorem configChunk_10 : (configChunk 10).map cfquiz = quizzes10 := by
  decide +kernel

/-- The quizzes of `configChunk 11`. -/
def quizzes11 : List Quiz :=
  [(.mk (.askR .qa8 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askLR .qa5 (.askLL .qa5 (.askR .qa5 (.ask1
    .qa5))) (.ask1 .qa5))) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))), (.mk (.askR .qa8 (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askR .qa5 (.ask1 .qa5))) (.askR .qa6 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa6 (.askLR
    .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR
    .qa6 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8
    .ask0) (.askR .qa6 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1
    .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.askR .qa5 (.ask1 .qa5)) (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1
    .qa6) (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR
    .qa6 (.askLR .qa6 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))))), (.mk
    (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa6 (.askR
    .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa8 .ask0) (.askR
    .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))), (.mk
    (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askLR .qa5 (.ask1 .qa5) (.askR .qa6
    (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5
    (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa5
    (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.askRR .qa5 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR
    .qa8 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askRR .qa5 (.askR
    .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa8 (.askLL .qa6 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5))
    (.ask1 .qa5)))) (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR .qa8 .ask0) (.askR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askRR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5))))))), (.mk (.askR .qa8 (.askLL .qa6 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6
    (.ask1 .qa5))))) (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR .qa8 .ask0) (.askR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5
    (.ask1 .qa5))))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5))
    (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6
    (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0)
    (.askR .qa6 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))),
    (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR
    .qa5 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR
    .qa6 (.ask1 .qa5) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))))), (.mk (.askR .qa8
    .ask0) (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))))]

theorem configChunk_11 : (configChunk 11).map cfquiz = quizzes11 := by
  decide +kernel

/-- The quizzes of `configChunk 12`. -/
def quizzes12 : List Quiz :=
  [(.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1
    .qa5) (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))))), (.mk (.askR .qa8
    .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5))
    (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askL .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa8 .ask0) (.askR .qa6
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))))),
    (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askLR
    .qa6 (.ask1 .qa6) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))))))), (.mk (.askR .qa8 (.askLL .qa6
    (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))))) (.askR .qa6 (.askLR .qa5 (.askR .qa6
    (.ask1 .qa5)) (.ask1 .qa5)))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askLR .qa6 (.ask1 .qa5) (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1
    .qa5))))))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR
    .qa5 (.askRR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))))))), (.mk (.askR .qa8
    .ask0) (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.ask1
    .qa5)))))), (.mk (.askR .qa8 (.askL .qa5 (.ask1 .qa5))) (.askR .qa6 (.askLR .qa6 (.askR .qa6
    (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6
    (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR
    .qa8 (.askL .qa5 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5)))) (.askR
    .qa6 (.ask1 .qa5))), (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa6 (.askL .qa6 (.askL .qa6
    (.ask1 .qa5))) (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa6
    (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))))),
    (.mk (.askR .qa8 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askLR
    .qa6 (.ask1 .qa6) (.askRR .qa6 (.askL .qa5 (.ask1 .qa5)))))))), (.mk (.askR .qa8 .ask0) (.askR
    .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))
    (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askL
    .qa5 (.ask1 .qa5)))), (.mk (.askR .qa8 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5)))
    (.askR .qa7 (.ask1 .qa5))), (.mk (.askR .qa8 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR
    .qa5 (.ask1 .qa5) (.ask1 .qa5)))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa7
    (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))))),
    (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askR .qa5 (.askRR
    .qa5 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa8 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7
    (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askR .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askL
    .qa6 (.ask1 .qa5)))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa7
    (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR .qa8 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5))) (.askR .qa7 (.ask1 .qa5))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))
    (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5
    (.ask1 .qa5)))) (.askR .qa7 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0)
    (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))),
    (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5))))))]

theorem configChunk_12 : (configChunk 12).map cfquiz = quizzes12 := by
  decide +kernel

/-- The quizzes of `configChunk 13`. -/
def quizzes13 : List Quiz :=
  [(.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askR .qa5 (.ask1 .qa5))) (.askR .qa7 (.askR .qa6 (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5))
    (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.ask1 .qa5))), (.mk (.askR .qa8 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8
    .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.askR .qa5 (.ask1
    .qa5)))))), (.mk (.askR .qa8 (.askR .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5)
    (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR
    .qa6 (.ask1 .qa5) (.askL .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.ask1 .qa5)))
    (.askR .qa7 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askL .qa5
    (.ask1 .qa5))) (.askR .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.mk (.askR
    .qa8 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5)))), (.mk (.askR .qa8 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))))
    (.askR .qa7 (.ask1 .qa5))), (.mk (.askR .qa8 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5))) (.askR
    .qa7 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askLR .qa5 (.ask1 .qa5)
    (.ask1 .qa5))) (.askR .qa7 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0)
    (.askR .qa7 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))),
    (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa7 (.askL .qa5
    (.ask1 .qa5)))), (.mk (.askR .qa8 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askLR
    .qa6 (.ask1 .qa5) (.ask1 .qa5)))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa5
    (.ask1 .qa5) (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR
    .qa7 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8
    (.askR .qa5 (.ask1 .qa5))) (.askR .qa7 (.askR .qa6 (.askR .qa5 (.askL .qa5 (.ask1 .qa5)))))),
    (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askRR
    .qa5 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa6 (.askL
    .qa5 (.ask1 .qa5)) (.askR .qa5 (.askRR .qa5 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa8
    .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5))))))), (.mk (.askR .qa8 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR .qa5 (.ask1
    .qa5) (.askRR .qa5 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askL .qa5 (.askLL .qa5
    (.askR .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), (.mk (.askR
    .qa8 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1
    .qa5)) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa7 (.askR .qa5
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR
    .qa8 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askRR .qa5
    (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR
    .qa7 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa6
    (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askL
    .qa6 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), (.mk
    (.askR .qa8 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5))))))]

theorem configChunk_13 : (configChunk 13).map cfquiz = quizzes13 := by
  decide +kernel

/-- The quizzes of `configChunk 14`. -/
def quizzes14 : List Quiz :=
  [(.mk (.askR .qa8 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))) (.askR .qa7 (.askL .qa6
    (.ask1 .qa5)))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.askL .qa6 (.ask1
    .qa5)) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7
    (.askR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askL .qa5 (.ask1
    .qa5))) (.askR .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5)))), (.mk (.askR .qa8
    (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR .qa5 (.ask1 .qa6) (.askL .qa6 (.ask1 .qa5))))),
    (.mk (.askR .qa8 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askL .qa5 (.askL .qa6
    (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askL
    .qa5 (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa6
    (.ask1 .qa5)) (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa7
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR
    .qa8 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1
    .qa5)))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa7
    (.askL .qa6 (.ask1 .qa5)))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askL .qa5 (.askL
    .qa6 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR .qa8
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askR .qa7 (.askR .qa6 (.ask1 .qa5)))),
    (.mk (.askR .qa8 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa6
    (.ask1 .qa5)))), (.mk (.askR .qa8 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))) (.askR
    .qa7 (.askL .qa6 (.ask1 .qa5)))), (.mk (.askR .qa8 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5))
    (.askL .qa6 (.ask1 .qa5)))) (.askR .qa7 (.ask1 .qa5))), (.mk (.askR .qa8 (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5))) (.askR .qa7 (.askR .qa6 (.askL .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8
    (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))),
    (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askL .qa6
    (.ask1 .qa5)))))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.askR
    .qa5 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askR .qa5 (.ask1 .qa5))) (.askR .qa7
    (.askR .qa6 (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askR .qa5 (.ask1
    .qa5))) (.askR .qa7 (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.askR .qa6 (.ask1
    .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa5 (.askR .qa6 (.ask1
    .qa5))) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR
    .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1 .qa5)))))), (.mk
    (.askR .qa8 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6
    (.askL .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa5
    (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa8 (.askL
    .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa6
    (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.mk (.askR .qa8 (.askL .qa6 (.askL .qa5 (.askR .qa5
    (.ask1 .qa5))))) (.askR .qa7 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0)
    (.askR .qa7 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.askR .qa5 (.askL .qa5 (.ask1
    .qa5)))))))]

theorem configChunk_14 : (configChunk 14).map cfquiz = quizzes14 := by
  decide +kernel

/-- The quizzes of `configChunk 15`. -/
def quizzes15 : List Quiz :=
  [(.mk (.askR .qa8 (.askR .qa5 (.ask1 .qa5))) (.askR .qa7 (.askR .qa6 (.askR .qa6 (.askR .qa5
    (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa8 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))))) (.askR .qa7 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa7 (.askR .qa5 (.askR .qa5 (.askR .qa6 (.askL .qa6 (.ask1 .qa5))))))),
    (.mk (.askR .qa8 (.askR .qa5 (.ask1 .qa5))) (.askR .qa7 (.askR .qa5 (.askR .qa5 (.askL .qa6
    (.askL .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa8 (.askL .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR
    .qa7 (.askR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa7
    (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askR .qa5
    (.ask1 .qa5))))))), (.mk (.askR .qa8 (.askLL .qa6 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa7
    (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askLL
    .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askLL .qa5 (.askR .qa5 (.ask1 .qa5))))) (.askR
    .qa7 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.mk (.askR .qa8 (.askLR .qa5
    (.askLL .qa6 (.askR .qa5 (.ask1 .qa5))) (.ask1 .qa5))) (.askR .qa7 (.askR .qa6 (.askL .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5))
    (.askR .qa5 (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6)))))), (.mk (.askR .qa8 (.askL
    .qa5 (.ask1 .qa5))) (.askR .qa7 (.askR .qa6 (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5))))))), (.mk (.askR .qa8 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))) (.askR .qa7
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askLR .qa6 (.askL .qa5 (.ask1
    .qa5)) (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), (.mk (.askR .qa8
    (.askR .qa6 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askL
    .qa6 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askL .qa6 (.askL .qa5 (.askL
    .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8
    (.askL .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5)))), (.mk (.askR .qa8 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR .qa6 (.askL
    .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR
    .qa8 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.askR .qa5 (.askR
    .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))))
    (.askR .qa7 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0) (.askR .qa7
    (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))))),
    (.mk (.askR .qa8 (.askLR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5))) (.askR .qa7
    (.askL .qa6 (.ask1 .qa5)))), (.mk (.askR .qa8 (.askL .qa6 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5)
    (.ask1 .qa5))))) (.askR .qa7 (.askL .qa6 (.ask1 .qa5)))), (.mk (.askR .qa8 (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5))) (.askR .qa7 (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))))), (.mk
    (.askR .qa8 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.askL
    .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa5 (.ask1 .qa6)
    (.askLR .qa5 (.askR .qa5 (.ask1 .qa6)) (.ask1 .qa6))))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR
    .qa7 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))))), (.mk
    (.askR .qa8 (.askR .qa5 (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6 (.askR .qa5 (.askL
    .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa5 (.ask1
    .qa5)) (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa8 (.askL .qa5
    (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa5 (.ask1 .qa6) (.askL .qa6 (.ask1 .qa5)))))]

theorem configChunk_15 : (configChunk 15).map cfquiz = quizzes15 := by
  decide +kernel

/-- The quizzes of `configChunk 16`. -/
def quizzes16 : List Quiz :=
  [(.mk (.askR .qa8 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askR .qa7 (.askR .qa6
    (.askL .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askLR .qa5 (.ask1 .qa6) (.askL
    .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6 (.askL .qa6 (.askR .qa5 (.ask1 .qa5)))))), (.mk
    (.askR .qa8 (.askL .qa5 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5)))) (.askR .qa7
    (.askL .qa5 (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askLL .qa6 (.askLR .qa5 (.askR
    .qa6 (.ask1 .qa5)) (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5)))), (.mk (.askR .qa8 (.askLL .qa5 (.askLR .qa5 (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5))))
    (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.mk (.askR .qa8 .ask0)
    (.askR .qa7 (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askR .qa5 (.askLR .qa6
    (.ask1 .qa6) (.askRR .qa5 (.askL .qa5 (.ask1 .qa5)))))))), (.mk (.askR .qa8 (.askL .qa6 (.askLR
    .qa5 (.ask1 .qa6) (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.askR
    .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa7
    (.askR .qa5 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askLR
    .qa7 (.ask1 .qa5) (.ask1 .qa5)))) (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR .qa8
    (.askLR .qa5 (.ask1 .qa5) (.askL .qa7 (.askR .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa5
    (.ask1 .qa5)))), (.mk (.askR .qa8 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR .qa7 (.askR
    .qa5 (.ask1 .qa5)) (.askL .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa5 (.ask1 .qa5)))), (.mk (.askR
    .qa8 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askL
    .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askLR .qa5 (.askL .qa5
    (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))) (.askR .qa7 (.ask1 .qa5))), (.mk (.askR
    .qa8 (.askL .qa5 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))))) (.askR .qa7 (.askL .qa5
    (.ask1 .qa5)))), (.mk (.askR .qa8 (.askLR .qa5 (.ask1 .qa6) (.askL .qa7 (.askR .qa5 (.ask1
    .qa5))))) (.askR .qa7 (.askR .qa5 (.ask1 .qa5)))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa7
    (.askLR .qa5 (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR
    .qa8 (.askR .qa5 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askL
    .qa5 (.askL .qa7 (.askR .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askL .qa5 (.ask1 .qa5)))
    (.askR .qa7 (.askLR .qa5 (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)))), (.mk (.askR
    .qa8 .ask0) (.askR .qa7 (.askLR .qa7 (.askL .qa5 (.ask1 .qa5)) (.askR .qa6 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa7 (.ask1 .qa5)
    (.askR .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa8 .ask0) (.askR .qa7
    (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askLR .qa7 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))))),
    (.mk (.askR .qa8 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR .qa5 (.askLR .qa7 (.ask1 .qa5)
    (.ask1 .qa6)) (.ask1 .qa5)))), (.mk (.askR .qa8 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR
    .qa5 (.askL .qa7 (.ask1 .qa5)) (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askLR .qa5
    (.askL .qa7 (.askL .qa6 (.ask1 .qa5))) (.askL .qa5 (.ask1 .qa5)))) (.askR .qa7 (.ask1 .qa5))),
    (.mk (.askR .qa8 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa7 (.askLR .qa6
    (.ask1 .qa5) (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa7 (.askLR .qa6 (.ask1
    .qa5) (.ask1 .qa5))))) (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR .qa8 (.askR .qa5
    (.ask1 .qa5))) (.askR .qa7 (.askR .qa6 (.askR .qa5 (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))))),
    (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.askL .qa7 (.askR .qa5 (.ask1 .qa5)))))) (.askR .qa7
    (.askL .qa6 (.ask1 .qa5))))]

theorem configChunk_16 : (configChunk 16).map cfquiz = quizzes16 := by
  decide +kernel

/-- The quizzes of `configChunk 17`. -/
def quizzes17 : List Quiz :=
  [(.mk (.askR .qa8 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askR .qa7 (.askR .qa7
    (.askL .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR
    .qa7 (.askL .qa5 (.askL .qa6 (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa8
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa7 (.askLR .qa5 (.askL .qa6 (.ask1
    .qa5)) (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL .qa5 (.askL .qa5 (.askL .qa7 (.askR .qa5
    (.ask1 .qa5)))))) (.askR .qa7 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askL
    .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR .qa5 (.askL .qa7 (.askR .qa6 (.ask1 .qa5))) (.askL .qa6
    (.ask1 .qa5))))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa6 (.askL .qa6 (.ask1 .qa5))
    (.askLR .qa5 (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))))), (.mk (.askR .qa8 .ask0)
    (.askR .qa7 (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.askR .qa5 (.askLR .qa7
    (.ask1 .qa6) (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askR .qa6 (.ask1 .qa5))) (.askR .qa7 (.askR
    .qa7 (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1 .qa5))))), (.mk (.askR .qa8
    (.askL .qa5 (.askL .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa5 (.askLR .qa7 (.askR .qa6
    (.ask1 .qa5)) (.ask1 .qa5)) (.ask1 .qa5)))), (.mk (.askR .qa8 (.ask1 .qa5)) (.askR .qa7 (.askLR
    .qa7 (.askR .qa6 (.ask1 .qa6)) (.askLR .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)) (.ask1
    .qa5))))), (.mk (.askR .qa8 (.askR .qa5 (.ask1 .qa5))) (.askR .qa7 (.askR .qa7 (.askLR .qa5
    (.ask1 .qa5) (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5)))))), (.mk (.askR .qa8 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5)))) (.askR .qa8 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.ask1 .qa5)))) (.askR .qa8 (.askR .qa5 (.ask1 .qa5)))),
    (.mk (.askR .qa8 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))) (.askR .qa8 (.askR .qa5 (.askR .qa6
    (.ask1 .qa5))))), (.mk (.askR .qa8 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1
    .qa5)))) (.askR .qa8 (.ask1 .qa5))), (.mk (.askR .qa8 (.askR .qa5 (.ask1 .qa5))) (.askR .qa8
    (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askR
    .qa5 (.ask1 .qa5))) (.askR .qa8 (.askR .qa5 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1
    .qa5))))), (.mk (.askR .qa8 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.askR .qa6 (.ask1 .qa5))))
    (.askR .qa8 (.ask1 .qa5))), (.mk (.askR .qa8 (.askLR .qa5 (.askL .qa6 (.ask1 .qa5)) (.ask1
    .qa5))) (.askR .qa8 (.askL .qa5 (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR .qa8 (.askLR .qa5
    (.ask1 .qa5) (.askR .qa6 (.askR .qa6 (.ask1 .qa5))))) (.askR .qa8 (.askR .qa5 (.ask1 .qa5)))),
    (.mk (.askR .qa8 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5))) (.askR .qa8 (.askLR .qa5
    (.askR .qa6 (.ask1 .qa6)) (.ask1 .qa5)))), (.mk (.askR .qa8 .ask0) (.askR .qa7 (.askLR .qa5
    (.askLR .qa8 (.askR .qa5 (.ask1 .qa5)) (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))),
    (.mk (.askR .qa9 .ask0) (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))))))), (.mk (.askR .qa9 .ask0) (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askRR
    .qa5 (.askR .qa5 (.ask1 .qa5)))))))), (.mk (.askR .qa9 .ask0) (.askR .qa5 (.askLR .qa5 (.ask1
    .qa5) (.askRR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))))), (.mk (.askR .qa9
    (.askL .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa6 (.ask1 .qa5))), (.mk (.askR
    .qa9 (.askL .qa5 (.askL .qa5 (.ask1 .qa5)))) (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.mk
    (.askR .qa9 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5))))))), (.mk (.askR .qa9 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5
    (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))))), (.mk (.askR .qa9 (.askL .qa5 (.ask1
    .qa5))) (.askR .qa6 (.askR .qa5 (.askLR .qa5 (.ask1 .qa5) (.askRR .qa5 (.askL .qa5 (.ask1
    .qa5))))))), (.mk (.askR .qa9 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.askR .qa5 (.askR .qa5
    (.ask1 .qa5)))))), (.mk (.askR .qa9 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) (.askR
    .qa6 (.ask1 .qa5)))]

theorem configChunk_17 : (configChunk 17).map cfquiz = quizzes17 := by
  decide +kernel

/-- The quizzes of `configChunk 18`. -/
def quizzes18 : List Quiz :=
  [(.mk (.askR .qa9 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.askR
    .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa9 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR
    .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa9 (.askL .qa5 (.askL .qa6
    (.askL .qa5 (.ask1 .qa5))))) (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.mk (.askR .qa9 .ask0)
    (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))))),
    (.mk (.askR .qa9 (.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa6 (.askR .qa5
    (.ask1 .qa5)))), (.mk (.askR .qa9 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa5
    (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa9 .ask0) (.askR .qa6 (.askLR .qa5
    (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR
    .qa9 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.ask1
    .qa5)))))), (.mk (.askR .qa9 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR
    .qa5 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa9 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6
    (.askR .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa9 .ask0) (.askR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR
    .qa9 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1
    .qa5)))))), (.mk (.askR .qa9 (.askLR .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5)))
    (.askR .qa6 (.ask1 .qa5))), (.mk (.askR .qa9 .ask0) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5)
    (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))))), (.mk (.askR .qa9 .ask0)
    (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.askR .qa5 (.ask1
    .qa5))))))), (.mk (.askR .qa9 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR
    .qa5 (.askR .qa5 (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa9 (.askL .qa5 (.askR .qa5
    (.ask1 .qa5)))) (.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5))))), (.mk (.askR
    .qa9 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askL
    .qa6 (.ask1 .qa5)))))))), (.mk (.askR .qa9 (.askLL .qa6 (.askLR .qa5 (.askL .qa5 (.askL .qa5
    (.ask1 .qa5))) (.askL .qa6 (.ask1 .qa5))))) (.askR .qa6 (.askL .qa5 (.ask1 .qa5)))), (.mk
    (.askR .qa9 .ask0) (.askR .qa6 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.askR .qa6
    (.askR .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa9 .ask0) (.askR .qa6 (.askLR .qa5 (.ask1 .qa5)
    (.askR .qa6 (.askR .qa6 (.askR .qa5 (.askL .qa6 (.ask1 .qa5)))))))), (.mk (.askR .qa9 (.askL
    .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))), (.mk
    (.askR .qa9 (.askLR .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5))) (.askR .qa7
    (.ask1 .qa5))), (.mk (.askR .qa9 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))) (.askR
    .qa7 (.askR .qa5 (.ask1 .qa5)))), (.mk (.askR .qa9 (.ask1 .qa5)) (.askR .qa7 (.askLR .qa6
    (.ask1 .qa5) (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))), (.mk (.askR .qa9 (.askL .qa5 (.askL
    .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), (.mk (.askR .qa9
    (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa7 (.askL .qa5 (.ask1 .qa5)))),
    (.mk (.askR .qa9 (.askLR .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))) (.ask1 .qa5))) (.askR .qa7
    (.ask1 .qa5))), (.mk (.askR .qa9 .ask0) (.askR .qa7 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5))
    (.askR .qa6 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa9 (.askL .qa5 (.askL
    .qa5 (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.mk
    (.askR .qa9 (.askLR .qa5 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))) (.askR .qa7 (.askR .qa5
    (.askL .qa6 (.ask1 .qa5))))), (.mk (.askR .qa9 (.askL .qa5 (.askLR .qa6 (.askL .qa5 (.ask1
    .qa5)) (.ask1 .qa5)))) (.askR .qa7 (.askL .qa5 (.ask1 .qa5))))]

theorem configChunk_18 : (configChunk 18).map cfquiz = quizzes18 := by
  decide +kernel

/-- The quizzes of `configChunk 19`. -/
def quizzes19 : List Quiz :=
  [(.mk (.askR .qa9 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.askR .qa5
    (.askL .qa6 (.ask1 .qa5)))))), (.mk (.askR .qa9 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askR
    .qa5 (.askLR .qa6 (.askL .qa5 (.ask1 .qa5)) (.ask1 .qa5))))), (.mk (.askR .qa9 (.askL .qa5
    (.ask1 .qa5))) (.askR .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.askR .qa5 (.ask1 .qa5))))),
    (.mk (.askR .qa9 (.askR .qa5 (.ask1 .qa5))) (.askR .qa7 (.askR .qa5 (.askR .qa5 (.askR .qa5
    (.askL .qa6 (.ask1 .qa5))))))), (.mk (.askR .qa9 (.askLR .qa5 (.askL .qa6 (.askL .qa6 (.ask1
    .qa5))) (.ask1 .qa5))) (.askR .qa7 (.ask1 .qa5))), (.mk (.askR .qa9 (.ask1 .qa5)) (.askR .qa7
    (.askLR .qa6 (.ask1 .qa5) (.askR .qa5 (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR
    .qa9 (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.ask1 .qa5)))) (.askR .qa7 (.askR .qa6 (.askR .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa9 (.askL .qa5 (.ask1 .qa5))) (.askR .qa7 (.askLR .qa5 (.ask1
    .qa6) (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))))), (.mk (.askR .qa9 (.askL .qa5 (.askL .qa6
    (.ask1 .qa5)))) (.askR .qa7 (.askLR .qa5 (.askR .qa6 (.ask1 .qa5)) (.ask1 .qa5)))), (.mk (.askR
    .qa9 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.askL .qa6 (.ask1 .qa5)))))) (.askR .qa7 (.askL .qa5
    (.ask1 .qa5)))), (.mk (.askR .qa9 (.askL .qa5 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))) (.askR
    .qa7 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5)))), (.mk (.askR .qa9 (.askLR .qa5 (.askL .qa5
    (.askLR .qa7 (.ask1 .qa5) (.ask1 .qa5))) (.ask1 .qa5))) (.askR .qa7 (.ask1 .qa5))), (.mk (.askR
    .qa9 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.ask1 .qa5))))) (.askR .qa8 (.askL .qa5 (.askL .qa5
    (.ask1 .qa5))))), (.mk (.askR .qa10 .ask0) (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5
    (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))))), (.mk (.askR .qa10 (.askL .qa5 (.askL .qa5 (.askL
    .qa5 (.askL .qa5 (.ask1 .qa5)))))) (.askR .qa6 (.ask1 .qa5))), (.mk (.askR .qa10 (.askL .qa5
    (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa6 (.askR .qa5 (.ask1 .qa5)))), (.mk (.askR
    .qa10 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1
    .qa5))))))), (.mk (.askR .qa10 (.askL .qa5 (.askL .qa5 (.askL .qa6 (.askL .qa5 (.ask1
    .qa5)))))) (.askR .qa6 (.ask1 .qa5))), (.mk (.askR .qa10 (.askL .qa5 (.askL .qa5 (.askL .qa5
    (.askL .qa6 (.ask1 .qa5)))))) (.askR .qa6 (.ask1 .qa5))), (.mk (.askR .qa10 .ask0) (.askR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))))),
    (.mk (.askR .qa10 (.askLR .qa5 (.askL .qa6 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5))) (.askR
    .qa6 (.askR .qa5 (.ask1 .qa5)))), (.mk (.askR .qa10 (.ask1 .qa5)) (.askR .qa6 (.askR .qa6
    (.askLR .qa5 (.ask1 .qa5) (.askR .qa6 (.askR .qa5 (.ask1 .qa5))))))), (.mk (.askR .qa10 (.askL
    .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))))) (.askR .qa7 (.askLR .qa5 (.ask1 .qa5) (.ask1
    .qa5)))), (.mk (.askR .qa10 (.askLR .qa5 (.askL .qa5 (.askL .qa5 (.ask1 .qa5))) (.ask1 .qa5)))
    (.askR .qa7 (.askR .qa5 (.ask1 .qa5)))), (.mk (.askR .qa11 .ask0) (.askR .qa5 (.askR .qa5
    (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5)))))))))]

theorem configChunk_19 : (configChunk 19).map cfquiz = quizzes19 := by
  decide +kernel

/-- The quizzes of the configuration chunks. -/
def quizzes : ℕ → List Quiz
  | 0 => quizzes0
  | 1 => quizzes1
  | 2 => quizzes2
  | 3 => quizzes3
  | 4 => quizzes4
  | 5 => quizzes5
  | 6 => quizzes6
  | 7 => quizzes7
  | 8 => quizzes8
  | 9 => quizzes9
  | 10 => quizzes10
  | 11 => quizzes11
  | 12 => quizzes12
  | 13 => quizzes13
  | 14 => quizzes14
  | 15 => quizzes15
  | 16 => quizzes16
  | 17 => quizzes17
  | 18 => quizzes18
  | 19 => quizzes19
  | _ => []

end MetaMathlibExt.FourColor.QuizTreeData

namespace MetaMathlibExt.FourColor

/-- The source rules of the rule fork for hub size 5. -/
def forkSource5 : List Part :=
  [(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr69 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 .nil))))), (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))]

/-- The target rules of the rule fork for hub size 5. -/
def forkTarget5 : List Part :=
  []

/-- The source rules of the rule fork for hub size 6. -/
def forkSource6 : List Part :=
  [(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr69 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil)))))),
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons
    .pr55 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59 .nil)))))), (.cons .pr56 .pr59 (.cons .pr55
    .pr55 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr66 .pr59 (.cons .pr56 .pr55
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr56 .pr59 (.cons .pr66 .pr55 (.cons .pr69 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr69 .pr59 (.cons6 .pr59 .pr55 (.cons .pr66 .pr56 (.cons .pr59 .pr59 .nil)))))),
    (.cons .pr66 .pr59 (.cons6 .pr56 .pr55 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr55 .pr55 (.cons .pr66 .pr56 (.cons .pr59 .pr59 .nil)))))), (.cons .pr66 .pr59 (.cons .pr55
    .pr56 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons6 .pr55 .pr56 (.cons .pr66 .pr66
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr66 .pr59 (.cons6 .pr66 .pr56 (.cons .pr79 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))]

/-- The target rules of the rule fork for hub size 6. -/
def forkTarget6 : List Part :=
  [(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr55 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons
    .pr66 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr66 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr55 (.cons .pr66 .pr56 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr56 (.cons .pr59 .pr55
    .nil))))), (.cons .pr59 .pr59 (.cons6 .pr59 .pr55 (.cons .pr66 .pr56 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons6 .pr56
    .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons6 .pr55 .pr56 (.cons .pr66 .pr66
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr66 .pr59 (.cons6 .pr66 .pr56 (.cons .pr59 .pr55 .nil)))))]

/-- The source rules of the rule fork for hub size 7. -/
def forkSource7 : List Part :=
  [(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr56 .pr59 (.cons
    .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr56 .pr59 (.cons .pr56
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55
    .pr59 .nil))))))), (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons
    .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55
    .pr59 (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr55 (.cons .pr66 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr66 .pr59 (.cons .pr55 .pr55 (.cons .pr89 .pr55 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79
    .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))),
    (.cons .pr55 .pr59 (.cons .pr66 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55
    .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr66 (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr66 (.cons .pr79 .pr59 (.cons .pr55
    .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil))))))), (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr55 (.cons .pr66 .pr55 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons
    .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))), (.cons .pr66
    .pr59 (.cons .pr55 .pr55 (.cons .pr89 .pr55 (.cons .pr69 .pr59 (.cons .pr66 .pr59 (.cons .pr66
    .pr59 (.cons .pr55 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr55 (.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr66 .pr59 .nil))))))), (.cons
    .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr79
    .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))),
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr55 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))), (.cons .pr56 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr55 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))), (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr55 (.cons
    .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66
    .pr59 (.cons .pr77 .pr55 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr66
    .pr59 .nil))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr77 .pr59 (.cons .pr55
    .pr55 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons7 .pr66 .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))), (.cons
    .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons7 .pr59 .pr59 .pr55 (.cons .pr55 .pr66
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr77 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr55 (.cons .pr79 .pr59 (.cons
    .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 .nil))))))), (.cons .pr56 .pr59 (.cons .pr77
    .pr55 (.cons7 .pr59 .pr69 .pr55 (.cons .pr66 .pr66 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons7 .pr66 .pr55 .pr69 (.cons
    .pr77 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))]

/-- The target rules of the rule fork for hub size 7. -/
def forkTarget7 : List Part :=
  [(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr66 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr56 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr55 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons .pr56
    .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr66 .pr56
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr66 .pr59 (.cons .pr55 .pr56 (.cons .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons6 .pr59
    .pr55 (.cons .pr66 .pr56 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons6 .pr56 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons6 .pr55 .pr56 (.cons .pr66 .pr66 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons6 .pr66 .pr56 (.cons
    .pr59 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr56 (.cons .pr66 .pr66 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr66 (.cons .pr55 .pr56 .nil))))), (.cons .pr55 .pr59 (.cons6 .pr56 .pr66 (.cons
    .pr66 .pr66 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr66 .pr59 (.cons6 .pr66 .pr66 (.cons .pr55 .pr56 .nil))))), (.cons .pr59 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr77 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons7 .pr56 .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons7 .pr59 .pr59 .pr55
    (.cons .pr56 .pr56 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr69 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr66 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr66 (.cons
    .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr55
    .pr55 (.cons .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons6 .pr59 .pr55 (.cons .pr77 .pr55
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr59 (.cons6 .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr66
    .pr59 (.cons7 .pr55 .pr66 .pr55 (.cons .pr55 .pr79 (.cons .pr59 .pr59 .nil))))), (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons7 .pr79 .pr55 .pr66 (.cons .pr66 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons7 .pr66 .pr66 .pr55 (.cons .pr55 .pr55
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr55 .pr66
    (.cons .pr66 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons6 .pr59 .pr66 (.cons7
    .pr55 .pr55 .pr79 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons7 .pr55 .pr79 .pr55 (.cons6 .pr55 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr55 .pr59 (.cons .pr55 .pr55 (.cons7 .pr66 .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons7 .pr59 .pr59 .pr55 (.cons .pr55 .pr66
    (.cons .pr55 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons7 .pr55 .pr55 .pr55
    (.cons .pr66 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons7
    .pr66 .pr55 .pr55 (.cons .pr66 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr55 .pr59 (.cons
    .pr66 .pr59 (.cons7 .pr56 .pr55 .pr55 (.cons .pr69 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr69 .pr59 (.cons7 .pr59 .pr55 .pr55 (.cons .pr66 .pr56 (.cons .pr55 .pr59
    .nil))))), (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons7 .pr55 .pr66 .pr55 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons7 .pr59 .pr55 .pr66
    (.cons .pr66 .pr55 (.cons .pr55 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons7 .pr59 .pr59 .pr55
    (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr77 .pr59 (.cons7 .pr55 .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr55 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr55 .pr66 (.cons .pr79 .pr66 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons7 .pr66 .pr66 .pr55 (.cons .pr55 .pr55
    (.cons .pr55 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr59 .pr55
    (.cons7 .pr55 .pr66 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons7 .pr59 .pr55
    .pr66 (.cons7 .pr55 .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr55
    .pr59 (.cons .pr66 .pr59 (.cons7 .pr66 .pr66 .pr55 (.cons .pr79 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons7 .pr55 .pr55 .pr66 (.cons .pr66 .pr66
    (.cons .pr55 .pr59 .nil))))), (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr79 (.cons7
    .pr56 .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))), (.cons
    .pr59 .pr59 (.cons7 .pr59 .pr59 .pr55 (.cons .pr77 .pr56 (.cons .pr66 .pr79 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons8 .pr55 .pr55 .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr59 .pr59 .pr55 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55 .pr55 .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons8 .pr59 .pr59
    .pr55 .pr55 (.cons .pr55 .pr55 (.cons .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons8 .pr55 .pr59 .pr59 .pr55 (.cons .pr55 .pr66 (.cons .pr59 .pr55 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr66 .pr55 .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr59
    .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55 .pr69 .pr59 .pr69 (.cons
    .pr55 .pr55 (.cons .pr59 .pr69 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons8 .pr55
    .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons
    .pr55 .pr55 (.cons8 .pr55 .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr55 .nil))))),
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons8 .pr55 .pr55 .pr55 .pr55 (.cons .pr79 .pr66 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons8 .pr66 .pr55 .pr55 .pr55
    (.cons .pr66 .pr55 (.cons .pr55 .pr59 .nil)))))]

/-- The source rules of the rule fork for hub size 8. -/
def forkSource8 : List Part :=
  [(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 .nil)))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr55
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 .nil)))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr55
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 .nil)))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    .nil)))))))), (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr55
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr55 (.cons .pr79 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))]

/-- The target rules of the rule fork for hub size 8. -/
def forkTarget8 : List Part :=
  [(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr66 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr56 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr55 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons .pr56
    .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr66 .pr56
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr66 .pr59 (.cons .pr55 .pr56 (.cons .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons6 .pr59
    .pr55 (.cons .pr66 .pr56 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons6 .pr56 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons6 .pr55 .pr56 (.cons .pr66 .pr66 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons6 .pr66 .pr56 (.cons
    .pr59 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr56 (.cons .pr66 .pr66 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr66 (.cons .pr55 .pr56 .nil))))), (.cons .pr55 .pr59 (.cons6 .pr56 .pr66 (.cons
    .pr66 .pr66 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr66 .pr59 (.cons6 .pr66 .pr66 (.cons .pr55 .pr56 .nil))))), (.cons .pr59 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr77 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons7 .pr56 .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons7 .pr59 .pr59 .pr55
    (.cons .pr56 .pr56 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr69 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr66 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr66 (.cons
    .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr55
    .pr55 (.cons .pr59 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr66
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr66 (.cons .pr55 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons6 .pr59
    .pr55 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons6 .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr66 .pr59 (.cons7 .pr55 .pr66 .pr55 (.cons .pr55 .pr79 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr79 .pr55 .pr66 (.cons .pr66 .pr55
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons7 .pr66 .pr66 .pr55
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7
    .pr55 .pr55 .pr66 (.cons .pr66 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons6
    .pr59 .pr66 (.cons7 .pr55 .pr55 .pr79 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr79 .pr55 (.cons6 .pr55 .pr66 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons7 .pr66 .pr66 .pr55 (.cons .pr55 .pr66
    (.cons .pr55 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons7 .pr66 .pr55 .pr66
    (.cons .pr69 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons7
    .pr55 .pr55 .pr55 (.cons .pr66 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons
    .pr66 .pr59 (.cons7 .pr66 .pr55 .pr55 (.cons .pr66 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons7 .pr59 .pr59 .pr55 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons7 .pr55 .pr55 .pr59
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr59 .pr55
    (.cons7 .pr55 .pr66 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons7 .pr59 .pr55
    .pr66 (.cons7 .pr55 .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr55 .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr59 .pr59 .pr55 (.cons .pr55
    .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55 .pr55
    .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons8 .pr59 .pr59 .pr55 .pr55 (.cons .pr55 .pr55 (.cons .pr59 .pr55 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr59 .pr59 .pr55 (.cons .pr55 .pr66 (.cons .pr59
    .pr55 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr66 .pr55 .pr59 .pr59 (.cons
    .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55
    .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr69 .nil))))), (.cons .pr59 .pr59 (.cons
    .pr55 .pr69 (.cons8 .pr55 .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr55 .nil))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55 .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons
    .pr59 .pr55 .nil)))))]

/-- The source rules of the rule fork for hub size 9. -/
def forkSource9 : List Part :=
  []

/-- The target rules of the rule fork for hub size 9. -/
def forkTarget9 : List Part :=
  [(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr66 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr56 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr55 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons .pr56
    .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr66 .pr56
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr66 .pr59 (.cons .pr55 .pr56 (.cons .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons6 .pr59
    .pr55 (.cons .pr66 .pr56 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons6 .pr56 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons6 .pr55 .pr56 (.cons .pr66 .pr66 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons6 .pr66 .pr56 (.cons
    .pr59 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr56 (.cons .pr66 .pr66 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr66 (.cons .pr55 .pr56 .nil))))), (.cons .pr55 .pr59 (.cons6 .pr56 .pr66 (.cons
    .pr66 .pr66 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr66 .pr59 (.cons6 .pr66 .pr66 (.cons .pr55 .pr56 .nil))))), (.cons .pr59 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr77 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons7 .pr56 .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons7 .pr59 .pr59 .pr55
    (.cons .pr56 .pr56 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr69 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr66 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr66 (.cons
    .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr55
    .pr55 (.cons .pr59 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr66
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr66 (.cons .pr55 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons6 .pr59
    .pr55 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons6 .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr66 .pr59 (.cons7 .pr55 .pr66 .pr55 (.cons .pr55 .pr79 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr79 .pr55 .pr66 (.cons .pr66 .pr55
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons7 .pr66 .pr66 .pr55
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7
    .pr55 .pr55 .pr66 (.cons .pr66 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons6
    .pr59 .pr66 (.cons7 .pr55 .pr55 .pr79 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr79 .pr55 (.cons6 .pr55 .pr66 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons7 .pr66 .pr66 .pr55 (.cons .pr55 .pr66
    (.cons .pr55 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons7 .pr66 .pr55 .pr66
    (.cons .pr69 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons7
    .pr55 .pr55 .pr55 (.cons .pr66 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons
    .pr66 .pr59 (.cons7 .pr66 .pr55 .pr55 (.cons .pr66 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons7 .pr59 .pr59 .pr55 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons7 .pr55 .pr55 .pr59
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr59 .pr55
    (.cons7 .pr55 .pr66 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons7 .pr59 .pr55
    .pr66 (.cons7 .pr55 .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr55 .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr59 .pr59 .pr55 (.cons .pr55
    .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55 .pr55
    .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons8 .pr59 .pr59 .pr55 .pr55 (.cons .pr55 .pr55 (.cons .pr59 .pr55 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr59 .pr59 .pr55 (.cons .pr55 .pr66 (.cons .pr59
    .pr55 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr66 .pr55 .pr59 .pr59 (.cons
    .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55
    .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr69 .nil))))), (.cons .pr59 .pr59 (.cons
    .pr55 .pr69 (.cons8 .pr55 .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr55 .nil))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55 .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons
    .pr59 .pr55 .nil)))))]

/-- The source rules of the rule fork for hub size 10. -/
def forkSource10 : List Part :=
  []

/-- The target rules of the rule fork for hub size 10. -/
def forkTarget10 : List Part :=
  [(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr66 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr56 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr55 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons .pr56
    .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr66 .pr56
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr66 .pr59 (.cons .pr55 .pr56 (.cons .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons6 .pr59
    .pr55 (.cons .pr66 .pr56 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons6 .pr56 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons6 .pr55 .pr56 (.cons .pr66 .pr66 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons6 .pr66 .pr56 (.cons
    .pr59 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr56 (.cons .pr66 .pr66 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr66 (.cons .pr55 .pr56 .nil))))), (.cons .pr55 .pr59 (.cons6 .pr56 .pr66 (.cons
    .pr66 .pr66 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr66 .pr59 (.cons6 .pr66 .pr66 (.cons .pr55 .pr56 .nil))))), (.cons .pr59 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr77 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons7 .pr56 .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons7 .pr59 .pr59 .pr55
    (.cons .pr56 .pr56 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr69 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr66 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr66 (.cons
    .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr55
    .pr55 (.cons .pr59 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr66
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr66 (.cons .pr55 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons6 .pr59
    .pr55 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons6 .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr66 .pr59 (.cons7 .pr55 .pr66 .pr55 (.cons .pr55 .pr79 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr79 .pr55 .pr66 (.cons .pr66 .pr55
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons7 .pr66 .pr66 .pr55
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7
    .pr55 .pr55 .pr66 (.cons .pr66 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons6
    .pr59 .pr66 (.cons7 .pr55 .pr55 .pr79 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr79 .pr55 (.cons6 .pr55 .pr66 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons7 .pr66 .pr66 .pr55 (.cons .pr55 .pr66
    (.cons .pr55 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons7 .pr66 .pr55 .pr66
    (.cons .pr69 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons7
    .pr55 .pr55 .pr55 (.cons .pr66 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons
    .pr66 .pr59 (.cons7 .pr66 .pr55 .pr55 (.cons .pr66 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons7 .pr59 .pr59 .pr55 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons7 .pr55 .pr55 .pr59
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr59 .pr55
    (.cons7 .pr55 .pr66 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons7 .pr59 .pr55
    .pr66 (.cons7 .pr55 .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr55 .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr59 .pr59 .pr55 (.cons .pr55
    .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55 .pr55
    .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons8 .pr59 .pr59 .pr55 .pr55 (.cons .pr55 .pr55 (.cons .pr59 .pr55 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr59 .pr59 .pr55 (.cons .pr55 .pr66 (.cons .pr59
    .pr55 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr66 .pr55 .pr59 .pr59 (.cons
    .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55
    .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr69 .nil))))), (.cons .pr59 .pr59 (.cons
    .pr55 .pr69 (.cons8 .pr55 .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr55 .nil))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55 .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons
    .pr59 .pr55 .nil)))))]

/-- The source rules of the rule fork for hub size 11. -/
def forkSource11 : List Part :=
  []

/-- The target rules of the rule fork for hub size 11. -/
def forkTarget11 : List Part :=
  [(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr66 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr56 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr55 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons .pr56
    .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr66 .pr56
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr66 .pr59 (.cons .pr55 .pr56 (.cons .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons6 .pr59
    .pr55 (.cons .pr66 .pr56 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons6 .pr56 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons6 .pr55 .pr56 (.cons .pr66 .pr66 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons6 .pr66 .pr56 (.cons
    .pr59 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr56 (.cons .pr66 .pr66 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr66 (.cons .pr55 .pr56 .nil))))), (.cons .pr55 .pr59 (.cons6 .pr56 .pr66 (.cons
    .pr66 .pr66 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr66 .pr59 (.cons6 .pr66 .pr66 (.cons .pr55 .pr56 .nil))))), (.cons .pr59 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr77 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons7 .pr56 .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons7 .pr59 .pr59 .pr55
    (.cons .pr56 .pr56 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr69 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr66 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr66 (.cons
    .pr59 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr55
    .pr55 (.cons .pr59 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr66
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr66 (.cons .pr55 .pr55 .nil))))), (.cons .pr59 .pr59 (.cons6 .pr59
    .pr55 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons6 .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr66 .pr59 (.cons7 .pr55 .pr66 .pr55 (.cons .pr55 .pr79 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr79 .pr55 .pr66 (.cons .pr66 .pr55
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons7 .pr66 .pr66 .pr55
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7
    .pr55 .pr55 .pr66 (.cons .pr66 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons6
    .pr59 .pr66 (.cons7 .pr55 .pr55 .pr79 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr79 .pr55 (.cons6 .pr55 .pr66 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons7 .pr66 .pr66 .pr55 (.cons .pr55 .pr66
    (.cons .pr55 .pr55 .nil))))), (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons7 .pr66 .pr55 .pr66
    (.cons .pr69 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr66 .pr59 (.cons7
    .pr55 .pr55 .pr55 (.cons .pr66 .pr66 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons
    .pr66 .pr59 (.cons7 .pr66 .pr55 .pr55 (.cons .pr66 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons
    .pr59 .pr59 (.cons7 .pr59 .pr59 .pr55 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons7 .pr55 .pr55 .pr59
    (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr59 .pr55
    (.cons7 .pr55 .pr66 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons7 .pr59 .pr55
    .pr66 (.cons7 .pr55 .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr55 .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr59 .pr59 .pr55 (.cons .pr55
    .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55 .pr55
    .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons8 .pr59 .pr59 .pr55 .pr55 (.cons .pr55 .pr55 (.cons .pr59 .pr55 .nil))))), (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons8 .pr55 .pr59 .pr59 .pr55 (.cons .pr55 .pr66 (.cons .pr59
    .pr55 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr66 .pr55 .pr59 .pr59 (.cons
    .pr55 .pr55 (.cons .pr59 .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55
    .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr69 .nil))))), (.cons .pr59 .pr59 (.cons
    .pr55 .pr69 (.cons8 .pr55 .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr59 .pr55 .nil))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons8 .pr55 .pr69 .pr59 .pr69 (.cons .pr55 .pr55 (.cons
    .pr59 .pr55 .nil)))))]

end MetaMathlibExt.FourColor

namespace MetaMathlibExt.FourColor

/-- **The quiz tree** (Gonthier's `the_quiz_tree`): `QuizTreeData.tree`, which equals
`cfquizTree theConfigs` (`cfquizTree_theConfigs`). -/
def theQuizTree : QuizTree := QuizTreeData.tree

/-- **The bucketed quiz tree**: `QuizTreeData.btree`, which equals `toB theQuizTree`
(`theBTree_eq`). -/
def theBTree : BTree := QuizTreeData.btree

/-- The bucketed quiz tree data is the bucketing of `theQuizTree`. -/
theorem theBTree_eq : theBTree = toB theQuizTree := by
  decide +kernel

/-- **Part reducibility** (Gonthier's `the_redpart`): `redpartB theBTree`, the bucketed search on
the quiz tree `theQuizTree`. -/
def theRedpart (p : Part) : Bool := redpartB theBTree p

/-- Gonthier's `no_fit_redpart` for `theRedpart`: in a plain cubic pentagonal map in which no
quiz of `theQuizTree` fits, no dart fits exactly a part accepted by `theRedpart`. -/
theorem no_fit_theRedpart {G : Hypermap} (hG : G.PlainCubicPentagonal)
    (hqt : ∀ y, ¬ G.QztFit y theQuizTree) {p : Part} (hp : theRedpart p = true) (x : G.Dart) :
    ¬ G.ExactFitp x p :=
  no_fit_redpartB hG hqt (by rw [← theBTree_eq]; exact hp) x

/-- **The rule forks** (Gonthier's `the_drule_fork`): precomputed `druleFork n` for
`5 ≤ n ≤ 11`, and `druleFork n` otherwise (`theDruleFork_eq`). -/
def theDruleFork : ℕ → List Part × List Part
  | 5 => (forkSource5, forkTarget5)
  | 6 => (forkSource6, forkTarget6)
  | 7 => (forkSource7, forkTarget7)
  | 8 => (forkSource8, forkTarget8)
  | 9 => (forkSource9, forkTarget9)
  | 10 => (forkSource10, forkTarget10)
  | 11 => (forkSource11, forkTarget11)
  | n => druleFork n

/-- The rule fork data is the rule fork, for every hub size. -/
theorem theDruleFork_eq (n : ℕ) : theDruleFork n = druleFork n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide +kernel
  | n + 12 => rfl

set_option maxRecDepth 100000 in
theorem theConfigs_eq_chunks :
    theConfigs = (List.range 20).flatMap QuizTreeData.configChunk := by
  decide +kernel

private lemma map_pair_eq_zip {α β γ : Type*} (f : α → β) (g : α → γ) (l : List α) :
    l.map (fun a => (f a, g a)) = (l.map f).zip (l.map g) := by
  induction l <;> simp_all

set_option maxRecDepth 100000 in
/-- The quiz tree data is the quiz tree of the configurations (Gonthier's `the_quiz_tree`). -/
theorem cfquizTree_theConfigs : cfquizTree theConfigs = theQuizTree := by
  have hq : ∀ k ∈ List.range 20,
      (QuizTreeData.configChunk k).map (fun cf => (cfquiz cf, cf.sym)) =
        (QuizTreeData.quizzes k).zip ((QuizTreeData.configChunk k).map Config.sym) := by
    intro k hk
    rw [map_pair_eq_zip]
    congr 1
    simp only [List.mem_range] at hk
    interval_cases k
    exacts [QuizTreeData.configChunk_0, QuizTreeData.configChunk_1,
      QuizTreeData.configChunk_2, QuizTreeData.configChunk_3, QuizTreeData.configChunk_4,
      QuizTreeData.configChunk_5, QuizTreeData.configChunk_6, QuizTreeData.configChunk_7,
      QuizTreeData.configChunk_8, QuizTreeData.configChunk_9, QuizTreeData.configChunk_10,
      QuizTreeData.configChunk_11, QuizTreeData.configChunk_12, QuizTreeData.configChunk_13,
      QuizTreeData.configChunk_14, QuizTreeData.configChunk_15, QuizTreeData.configChunk_16,
      QuizTreeData.configChunk_17, QuizTreeData.configChunk_18, QuizTreeData.configChunk_19]
  rw [cfquizTree, cfquizTreeRec_eq, theConfigs_eq_chunks, List.map_flatMap,
    List.flatMap_congr hq]
  decide +kernel

end MetaMathlibExt.FourColor
