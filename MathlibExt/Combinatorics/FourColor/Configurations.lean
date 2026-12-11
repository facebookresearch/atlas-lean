/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/configurations.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.CfMap

/-!
# The 633 reducible configurations

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`configurations.v`). The configurations are those of N. Robertson, D. P. Sanders,
P. D. Seymour and R. Thomas.

`theConfigs` lists the construction programs of the 633 reducible configurations of
Robertson, Sanders, Seymour and Thomas in Gonthier's encoding, configuration `n` at
index `n - 1`.

Each configuration is written token for token as in `configurations.v`, in Gonthier's
concrete syntax `config% [*] s₁ … sₙ`: the numerals before the first `H` form the
contract reference, `*` sets the symmetry flag, and the remaining steps (`H`, `Y`, and
a numeral `n` for the rotation `r n`) form the construction program, read right to left.

## Main results

* `theConfigs_length`: there are 633 configurations.
* `configProg_of_mem_theConfigs`: each construction program is well formed
  (`configProg`: only `r n`, `y`, `h` steps, ending with a `y`), and each starts with
  an `h`.
* `theConfigs_ringSizes`, `theConfigs_ringSize_histogram`: the ring size of every
  configuration; 1 of ring size 6, 1 of ring size 7, 5 of ring size 8, 8 of ring size 9, 31 of ring
  size 10, 81 of ring size 11, 175 of ring size 12, 194 of ring size 13, 137 of ring size 14.
* `theConfigs_contractSizes_histogram`: contract references of sizes 1 to 4 occur
  513, 15, 61 and 44 times.

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008),
  1382–1393; the Coq development math-comp/fourcolor.
* N. Robertson, D. P. Sanders, P. D. Seymour, R. Thomas, *The four-colour theorem*, J. Combin.
  Theory Ser. B 70 (1997), 2–44.
-/

namespace MetaMathlibExt.FourColor

@[expose] public section

/-- Configuration 1 (Gonthier's `cf001`): ring size 6, symmetric. -/
def cf001 : Config := config% * 13 H 3 H 5 H 5 Y 4 H 4 Y 2 Y 1 Y

/-- Configuration 2 (Gonthier's `cf002`): ring size 7, symmetric. -/
def cf002 : Config := config% * 6 H 2 H 6 Y 4 H 1 Y 4 H 4 Y 2 Y Y

/-- Configuration 3 (Gonthier's `cf003`): ring size 8, symmetric. -/
def cf003 : Config := config% * 17 H 1 H 6 H 1 Y 4 H 6 H 6 H 6 Y Y 4 H 1 Y 3 Y 1 Y

/-- Configuration 4 (Gonthier's `cf004`): ring size 8, symmetric. -/
def cf004 : Config := config% * 1 2 12 13 H 2 H 7 Y 5 H 1 Y 4 H 1 Y 4 Y 2 Y 2 Y

/-- Configuration 5 (Gonthier's `cf005`): ring size 8, symmetric. -/
def cf005 : Config := config% * 10 H 6 H 1 Y 5 H 1 Y 4 H 1 Y 4 H 4 Y 2 Y Y

/-- Configuration 6 (Gonthier's `cf006`): ring size 9. -/
def cf006 : Config := config% 19 H 2 H 8 Y 4 H 7 H 2 H 7 Y 6 H 1 Y 1 Y 2 H 4 Y 2 Y Y

/-- Configuration 7 (Gonthier's `cf007`): ring size 9, symmetric. -/
def cf007 : Config := config% * 17 H 3 H 8 H 8 Y 6 H 1 Y 5 H 1 Y 5 Y 3 Y 2 Y Y

/-- Configuration 8 (Gonthier's `cf008`): ring size 8, symmetric. -/
def cf008 : Config := config% * 6 H 2 H 7 Y 3 H 6 Y 2 H 1 H 1 Y H 4 Y Y 1 Y

/-- Configuration 9 (Gonthier's `cf009`): ring size 10, symmetric. -/
def cf009 : Config := config% * 26 H 8 H 1 Y 7 H 7 H 1 Y 5 H 7 Y 3 H 6 H 6 Y Y Y 3 Y Y

/-- Configuration 10 (Gonthier's `cf010`): ring size 10. -/
def cf010 : Config := config% 20 H 2 H 9 Y 4 H 2 H 8 Y 3 H 1 Y 6 H 1 Y 1 Y 2 H 4 Y 2 Y Y

/-- Configuration 11 (Gonthier's `cf011`): ring size 10, symmetric. -/
def cf011 : Config := config% * 1 2 8 9 H 8 H 1 Y 7 H 1 Y 5 H 1 H 6 H 1 Y 2 H 6 Y Y Y 3 Y 2 Y

/-- Configuration 12 (Gonthier's `cf012`): ring size 9, symmetric. -/
def cf012 : Config := config% * 6 H 2 H 8 Y 3 H 7 Y 3 H 6 Y 2 H 1 Y H 4 Y Y 1 Y

/-- Configuration 13 (Gonthier's `cf013`): ring size 10. -/
def cf013 : Config := config% 23 H 3 H 9 H 9 Y 7 H 1 Y 5 H 2 H 7 Y 6 Y 4 Y 3 Y 2 Y 1 Y

/-- Configuration 14 (Gonthier's `cf014`): ring size 10, symmetric. -/
def cf014 : Config := config% * 14 H 8 H 1 Y 7 H 1 Y 6 H 1 Y 5 H 1 Y 5 H 5 Y 2 Y 3 Y 1 Y

/-- Configuration 15 (Gonthier's `cf015`): ring size 11. -/
def cf015 : Config := config% 8 9 15 16 H 9 H 1 Y 8 H 8 H 1 Y 7 H 1 Y 6 H 7 Y 2 H 6 Y Y Y 3 Y 2 Y

/-- Configuration 16 (Gonthier's `cf016`): ring size 11. -/
def cf016 : Config := config% 30 H 2 H 10 Y 3 H 9 Y 5 H 8 H 2 H 8 Y 6 H 1 H 1 Y 1 Y 1 Y 3 Y 2 Y 1 Y

/-- Configuration 17 (Gonthier's `cf017`): ring size 11, symmetric. -/
def cf017 : Config := config% * 26 H 2 H 10 Y 4 H 8 H 1 Y 3 H 8 Y 4 H 7 H 7 Y 3 Y 4 Y 3 Y Y 1 Y

/-- Configuration 18 (Gonthier's `cf018`): ring size 11. -/
def cf018 : Config := config% 26 H 9 H 1 Y 8 H 1 Y 6 H 2 H 8 Y 6 H 1 Y 6 H 6 Y 3 Y 3 Y Y 1 Y

/-- Configuration 19 (Gonthier's `cf019`): ring size 10, symmetric. -/
def cf019 : Config := config% * 6 H 2 H 9 Y 3 H 8 Y 3 H 7 Y 2 H 1 H 1 Y H 5 Y Y Y 1 Y

/-- Configuration 20 (Gonthier's `cf020`): ring size 12. -/
def cf020 : Config := config% 1 2 8 9 H 10 H 1 Y 9 H 1 Y 8 H 7 H 2 H 9 Y 5 Y 3 H 7 H 7 Y Y Y 3 Y 1
    Y 2 Y

/-- Configuration 21 (Gonthier's `cf021`): ring size 11, symmetric. -/
def cf021 : Config := config% * 6 H 2 H 10 Y 3 H 9 Y 3 H 8 Y 3 H 7 Y 2 H 1 Y H 5 Y Y Y 1 Y

/-- Configuration 22 (Gonthier's `cf022`): ring size 12. -/
def cf022 : Config := config% 29 H 2 H 11 Y 3 H 10 Y 4 H 8 H 1 Y 3 H 8 Y 2 H 1 H 1 Y 5 Y 3 Y 1 Y Y
    1 Y

/-- Configuration 23 (Gonthier's `cf023`): ring size 13. -/
def cf023 : Config := config% 1 2 8 9 H 2 H 12 Y 3 H 11 Y 3 H 2 H 10 Y 3 H 9 Y 5 Y 6 H 1 H 1 Y 1 Y
    1 Y 3 Y 2 Y 1 Y

/-- Configuration 24 (Gonthier's `cf024`): ring size 8, symmetric. -/
def cf024 : Config := config% * 6 H 2 H 7 Y 5 H 1 Y 5 H 5 H 5 Y 3 Y Y Y

/-- Configuration 25 (Gonthier's `cf025`): ring size 9, symmetric. -/
def cf025 : Config := config% * 25 H 3 H 7 H 1 Y 4 H 1 H 1 H 1 Y 1 Y 1 Y 2 H 4 Y 2 Y 1 Y

/-- Configuration 26 (Gonthier's `cf026`): ring size 9. -/
def cf026 : Config := config% 19 H 7 H 1 Y 3 H 7 Y 4 H 5 H 1 Y 2 Y 3 Y 1 Y 2 Y

/-- Configuration 27 (Gonthier's `cf027`): ring size 9. -/
def cf027 : Config := config% 6 H 2 H 8 Y 6 H 1 Y 4 H 6 Y 3 H 1 Y 4 H 1 Y 3 Y 1 Y

/-- Configuration 28 (Gonthier's `cf028`): ring size 10. -/
def cf028 : Config := config% 26 H 2 H 9 Y 4 H 3 H 7 H 1 Y 5 H 1 H 1 Y 1 Y 1 Y 1 Y 2 Y 1 Y

/-- Configuration 29 (Gonthier's `cf029`): ring size 10, symmetric. -/
def cf029 : Config := config% * 4 5 21 25 H 8 H 1 Y 7 H 1 Y 5 H 1 H 6 H 1 Y 6 H 1 Y 1 Y 1 Y 1 Y 2 Y

/-- Configuration 30 (Gonthier's `cf030`): ring size 10. -/
def cf030 : Config := config% 19 H 2 H 9 Y 4 H 8 H 2 H 8 Y 7 H 1 Y 1 Y 3 H 5 H 5 Y 3 Y Y Y

/-- Configuration 31 (Gonthier's `cf031`): ring size 10. -/
def cf031 : Config := config% 18 H 2 H 9 Y 6 H 8 H 2 H 8 Y 2 H 7 Y Y 5 H 1 Y 4 H 1 Y 3 Y 1 Y

/-- Configuration 32 (Gonthier's `cf032`): ring size 10. -/
def cf032 : Config := config% 23 H 2 H 9 Y 7 H 1 Y 4 H 3 H 7 H 7 Y 6 Y 4 Y Y 3 Y 1 Y

/-- Configuration 33 (Gonthier's `cf033`): ring size 10. -/
def cf033 : Config := config% 24 H 3 H 9 H 9 Y 6 H 2 H 8 Y 6 H 1 Y 6 Y 4 Y Y 2 Y 2 Y

/-- Configuration 34 (Gonthier's `cf034`): ring size 10. -/
def cf034 : Config := config% 15 H 8 H 1 Y 7 H 1 Y 5 H 2 H 7 Y 5 H 1 Y 4 Y 3 Y Y 2 Y

/-- Configuration 35 (Gonthier's `cf035`): ring size 10. -/
def cf035 : Config := config% 6 H 2 H 9 Y 7 H 1 Y 6 H 1 Y 5 H 6 Y 4 Y 4 H 4 Y 2 Y Y

/-- Configuration 36 (Gonthier's `cf036`): ring size 10, symmetric. -/
def cf036 : Config := config% * 23 H 7 H 1 H 1 Y 3 H 8 Y 4 H 6 H 1 Y 2 Y 3 Y 1 Y 1 Y 2 Y

/-- Configuration 37 (Gonthier's `cf037`): ring size 10, symmetric. -/
def cf037 : Config := config% * 23 H 2 H 9 Y 7 H 1 Y 5 H 2 H 7 Y 6 H 6 Y 4 Y 2 Y 2 Y 1 Y

/-- Configuration 38 (Gonthier's `cf038`): ring size 9. -/
def cf038 : Config := config% 10 H 2 H 8 Y 3 H 7 Y 3 H 6 Y 2 H 1 H 1 Y H 4 Y Y 1 Y

/-- Configuration 39 (Gonthier's `cf039`): ring size 11, symmetric. -/
def cf039 : Config := config% * 1 2 8 9 H 2 H 10 Y 3 H 9 Y 3 H 3 H 7 H 1 Y 6 H 1 Y 1 Y 1 Y 1 Y 2 Y
    1 Y

/-- Configuration 40 (Gonthier's `cf040`): ring size 11. -/
def cf040 : Config := config% 11 12 21 26 H 2 H 10 Y 4 H 2 H 9 Y 3 H 8 Y 5 H 1 H 1 Y 1 Y 1 Y 1 Y 2
    Y 1 Y

/-- Configuration 41 (Gonthier's `cf041`): ring size 11. -/
def cf041 : Config := config% 20 H 2 H 10 Y 5 H 2 H 9 Y 3 H 1 Y 7 H 1 Y 1 Y 3 H 5 H 5 Y 3 Y Y Y

/-- Configuration 42 (Gonthier's `cf042`): ring size 11. -/
def cf042 : Config := config% 23 H 2 H 10 Y 3 H 9 Y 4 H 8 H 2 H 8 Y 7 H 1 Y 1 Y 2 H 5 Y Y 1 Y 2 Y

/-- Configuration 43 (Gonthier's `cf043`): ring size 11. -/
def cf043 : Config := config% 30 H 8 H 2 H 10 Y 8 H 1 Y 6 H 1 H 7 H 1 Y 2 H 7 Y Y Y 3 Y 1 Y 2 Y

/-- Configuration 44 (Gonthier's `cf044`): ring size 11. -/
def cf044 : Config := config% 25 H 2 H 10 Y 4 H 8 H 1 Y 4 H 8 H 2 H 8 Y 2 H 7 Y Y Y Y 3 Y 1 Y

/-- Configuration 45 (Gonthier's `cf045`): ring size 10, symmetric. -/
def cf045 : Config := config% * 24 H 6 H 3 H 9 H 9 Y 6 H 1 H 7 H 1 Y 2 H 7 Y Y Y 4 H 4 Y 2 Y Y

/-- Configuration 46 (Gonthier's `cf046`): ring size 10. -/
def cf046 : Config := config% 18 H 8 H 1 Y 6 H 1 H 7 H 1 Y 2 H 7 Y Y 4 H 1 H 1 Y H 4 Y Y 1 Y

/-- Configuration 47 (Gonthier's `cf047`): ring size 11, symmetric. -/
def cf047 : Config := config% * 25 H 3 H 10 H 10 Y 8 H 1 Y 7 H 1 Y 6 H 1 Y 6 Y 4 Y 2 Y 3 Y Y

/-- Configuration 48 (Gonthier's `cf048`): ring size 10. -/
def cf048 : Config := config% 27 H 2 H 9 Y 3 H 8 Y 3 H 7 Y 4 H 5 H 1 Y H 5 Y Y 1 Y 2 Y

/-- Configuration 49 (Gonthier's `cf049`): ring size 11. -/
def cf049 : Config := config% 28 H 2 H 10 Y 3 H 9 Y 3 H 8 Y 4 H 6 H 1 Y 2 H 1 Y 5 Y 4 Y 3 Y Y

/-- Configuration 50 (Gonthier's `cf050`): ring size 11. -/
def cf050 : Config := config% 27 H 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 6 H 1 Y 6 H 6 Y 2 Y 2 Y 2 Y 1 Y

/-- Configuration 51 (Gonthier's `cf051`): ring size 11. -/
def cf051 : Config := config% 14 H 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 1 Y 6 H 6 H 6 Y 3 Y Y 3 Y 1 Y

/-- Configuration 52 (Gonthier's `cf052`): ring size 11. -/
def cf052 : Config := config% 24 H 3 H 9 H 1 Y 3 H 9 Y 3 H 8 Y 3 H 7 Y 2 H 1 Y 1 Y 3 Y 3 Y Y

/-- Configuration 53 (Gonthier's `cf053`): ring size 11. -/
def cf053 : Config := config% 23 H 9 H 1 Y 6 H 3 H 9 H 9 Y 7 H 1 Y 6 H 1 Y 5 Y Y 3 Y 1 Y 1 Y

/-- Configuration 54 (Gonthier's `cf054`): ring size 11. -/
def cf054 : Config := config% 28 H 3 H 10 H 10 Y 7 H 2 H 9 Y 6 H 2 H 8 Y 7 Y 5 Y Y 3 Y 2 Y Y

/-- Configuration 55 (Gonthier's `cf055`): ring size 11. -/
def cf055 : Config := config% 28 H 9 H 1 Y 8 H 1 Y 6 H 2 H 8 Y 6 H 1 Y 4 Y 2 H 1 Y 1 Y Y 2 Y

/-- Configuration 56 (Gonthier's `cf056`): ring size 11. -/
def cf056 : Config := config% 28 H 9 H 1 Y 8 H 1 Y 5 H 3 H 8 H 8 Y 6 H 1 Y 5 Y 3 Y 1 Y 2 Y Y

/-- Configuration 57 (Gonthier's `cf057`): ring size 11. -/
def cf057 : Config := config% 7 H 3 H 10 H 10 Y 8 H 1 Y 7 H 1 Y 6 H 7 Y 5 Y 4 H 5 Y 3 Y Y Y

/-- Configuration 58 (Gonthier's `cf058`): ring size 11. -/
def cf058 : Config := config% 26 H 3 H 10 H 10 Y 8 H 1 Y 5 H 3 H 8 H 8 Y 7 Y 5 Y Y Y 3 Y 1 Y

/-- Configuration 59 (Gonthier's `cf059`): ring size 11. -/
def cf059 : Config := config% 28 H 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 6 H 1 Y 6 H 6 Y Y Y 2 Y 2 Y

/-- Configuration 60 (Gonthier's `cf060`): ring size 11. -/
def cf060 : Config := config% 21 H 2 H 10 Y 7 H 2 H 9 Y 5 H 3 H 8 H 8 Y 7 Y 4 Y 1 Y 3 Y 2 Y Y

/-- Configuration 61 (Gonthier's `cf061`): ring size 11. -/
def cf061 : Config := config% 6 H 2 H 10 Y 8 H 1 Y 7 H 1 Y 5 H 7 Y 2 H 1 H 1 Y 1 Y Y 3 Y 1 Y

/-- Configuration 62 (Gonthier's `cf062`): ring size 12. -/
def cf062 : Config := config% 8 9 15 16 H 2 H 11 Y 3 H 2 H 10 Y 3 H 9 Y Y 4 H 7 H 7 H 7 Y Y Y 4 Y Y
    Y

/-- Configuration 63 (Gonthier's `cf063`): ring size 12. -/
def cf063 : Config := config% 31 H 10 H 1 Y 9 H 8 H 2 H 10 Y 8 H 1 Y 7 H 8 Y 2 H 7 Y Y Y 3 Y 1 Y 2
    Y

/-- Configuration 64 (Gonthier's `cf064`): ring size 12. -/
def cf064 : Config := config% 4 5 22 27 H 2 H 11 Y 3 H 10 Y 3 H 2 H 9 Y 3 H 8 Y 6 H 7 Y Y Y 4 H 1 Y
    3 Y 1 Y

/-- Configuration 65 (Gonthier's `cf065`): ring size 12. -/
def cf065 : Config := config% 31 H 2 H 11 Y 4 H 2 H 10 Y 4 H 8 H 1 Y 8 Y 6 H 1 H 1 Y 1 Y 1 Y 1 Y 2
    Y 1 Y

/-- Configuration 66 (Gonthier's `cf066`): ring size 12. -/
def cf066 : Config := config% 1 2 8 9 H 2 H 11 Y 3 H 10 Y 4 H 3 H 8 H 1 Y 7 H 1 Y 7 H 1 Y 1 Y 1 Y 1
    Y 2 Y 1 Y

/-- Configuration 67 (Gonthier's `cf067`): ring size 12. -/
def cf067 : Config := config% 34 H 10 H 1 Y 8 H 2 H 10 Y 6 H 1 H 8 H 1 Y 3 H 8 H 8 Y Y Y 3 Y 1 Y 3
    Y Y

/-- Configuration 68 (Gonthier's `cf068`): ring size 12. -/
def cf068 : Config := config% 32 H 9 H 2 H 11 Y 9 H 1 Y 6 H 1 H 8 H 1 Y 8 H 1 Y 1 Y 2 H 6 Y 5 Y 3 Y
    1 Y 1 Y

/-- Configuration 69 (Gonthier's `cf069`): ring size 12, symmetric. -/
def cf069 : Config := config% * 25 H 10 H 1 Y 9 H 9 H 1 Y 7 H 1 H 8 H 1 Y 2 H 8 Y Y Y 4 H 1 Y 4 Y 2
    Y Y

/-- Configuration 70 (Gonthier's `cf070`): ring size 11. -/
def cf070 : Config := config% 33 H 2 H 10 Y 3 H 2 H 9 Y 5 H 8 H 7 H 1 H 1 H 1 Y 1 Y Y 1 Y 1 Y 2 Y 1
    Y

/-- Configuration 71 (Gonthier's `cf071`): ring size 11. -/
def cf071 : Config := config% 21 H 9 H 1 Y 7 H 8 H 1 Y 6 H 1 H 1 H 8 H 8 Y Y 1 Y Y 4 H 1 Y 3 Y 1 Y

/-- Configuration 72 (Gonthier's `cf072`): ring size 11. -/
def cf072 : Config := config% 25 H 9 H 1 Y 8 H 6 H 3 H 9 H 9 Y 7 H 8 Y 2 H 7 Y Y Y 4 H 4 Y 2 Y Y

/-- Configuration 73 (Gonthier's `cf073`): ring size 12. -/
def cf073 : Config := config% 25 H 2 H 11 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 3 H 7 Y 2 H 1 Y 4 Y 3 Y 1 Y Y

/-- Configuration 74 (Gonthier's `cf074`): ring size 12. -/
def cf074 : Config := config% 15 H 10 H 1 Y 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 6 H 1 Y 5 Y 3 Y 3 Y 3 Y 1 Y

/-- Configuration 75 (Gonthier's `cf075`): ring size 12. -/
def cf075 : Config := config% 15 29 H 3 H 11 H 11 Y 9 H 1 Y 8 H 1 Y 6 H 2 H 8 Y 7 Y 5 Y 3 Y 3 Y Y Y

/-- Configuration 76 (Gonthier's `cf076`): ring size 12, symmetric. -/
def cf076 : Config := config% * 27 H 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 1 Y 6 H 6 Y 2 Y 4 Y Y Y

/-- Configuration 77 (Gonthier's `cf077`): ring size 10, symmetric. -/
def cf077 : Config := config% * 14 H 2 H 9 Y 3 H 8 Y 3 H 7 Y 3 H 6 Y 2 H 1 H 1 Y H 4 Y Y 1 Y

/-- Configuration 78 (Gonthier's `cf078`): ring size 11. -/
def cf078 : Config := config% 14 H 2 H 10 Y 3 H 9 Y 3 H 8 Y 3 H 7 Y 2 H 1 H 1 Y 1 Y 4 H 1 Y 3 Y 1 Y

/-- Configuration 79 (Gonthier's `cf079`): ring size 12. -/
def cf079 : Config := config% 18 H 2 H 11 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 3 H 7 Y 3 H 5 H 1 Y 2 Y 1 Y Y
    Y

/-- Configuration 80 (Gonthier's `cf080`): ring size 12. -/
def cf080 : Config := config% 27 H 3 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 2 H 1 H 1 Y 1 Y 4 Y 3 Y Y
    Y

/-- Configuration 81 (Gonthier's `cf081`): ring size 12. -/
def cf081 : Config := config% 30 H 10 H 1 Y 9 H 1 Y 6 H 3 H 9 H 9 Y 7 H 1 Y 7 H 7 Y 3 Y 1 Y 3 Y Y 1
    Y

/-- Configuration 82 (Gonthier's `cf082`): ring size 11. -/
def cf082 : Config := config% 14 H 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 1 Y 5 H 1 H 1 Y H 5 Y Y Y 1 Y

/-- Configuration 83 (Gonthier's `cf083`): ring size 13. -/
def cf083 : Config := config% 4 5 25 30 H 11 H 1 Y 10 H 1 Y 9 H 9 H 1 Y 8 H 1 Y 8 H 8 H 8 Y Y Y Y 3
    Y 1 Y 1 Y

/-- Configuration 84 (Gonthier's `cf084`): ring size 12. -/
def cf084 : Config := config% 20 H 10 H 1 Y 9 H 1 Y 7 H 8 H 1 Y 7 H 1 Y 3 H 1 H 1 Y 1 Y Y 3 Y 1 Y 1
    Y

/-- Configuration 85 (Gonthier's `cf085`): ring size 12. -/
def cf085 : Config := config% 30 H 10 H 1 Y 9 H 1 Y 6 H 3 H 9 H 9 Y 7 H 1 Y 7 H 1 Y 1 Y Y 3 Y 1 Y Y

/-- Configuration 86 (Gonthier's `cf086`): ring size 12. -/
def cf086 : Config := config% 26 H 10 H 1 Y 9 H 1 Y 5 H 4 H 9 H 9 H 9 Y 7 H 1 Y 5 Y 4 Y 1 Y 3 Y Y Y

/-- Configuration 87 (Gonthier's `cf087`): ring size 13. -/
def cf087 : Config := config% 25 H 11 H 1 Y 10 H 1 Y 8 H 9 H 1 Y 3 H 1 Y 1 Y 7 H 1 Y 1 Y 3 H 5 H 5
    Y 3 Y Y Y

/-- Configuration 88 (Gonthier's `cf088`): ring size 13. -/
def cf088 : Config := config% 35 H 11 H 1 Y 10 H 10 H 1 Y 8 H 2 H 10 Y 7 H 9 Y 3 H 8 H 8 Y Y Y 3 Y
    1 Y 3 Y Y

/-- Configuration 89 (Gonthier's `cf089`): ring size 12. -/
def cf089 : Config := config% 8 9 15 16 H 10 H 1 Y 9 H 9 H 1 Y 8 H 1 Y 6 H 1 H 1 H 8 H 8 Y Y 1 Y Y
    Y 3 Y 1 Y

/-- Configuration 90 (Gonthier's `cf090`): ring size 12, symmetric. -/
def cf090 : Config := config% * 14 15 21 22 H 8 H 3 H 11 H 11 Y 9 H 9 H 1 Y 8 H 1 Y 6 H 8 Y 3 H 7 Y
    Y Y Y 3 Y 1 Y

/-- Configuration 91 (Gonthier's `cf091`): ring size 13. -/
def cf091 : Config := config% 34 H 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 7 H 1 H 8 H 1 Y 8 H 1 Y 1 Y 2 H 6
    Y Y Y Y Y

/-- Configuration 92 (Gonthier's `cf092`): ring size 12. -/
def cf092 : Config := config% 28 H 8 H 3 H 11 H 11 Y 9 H 1 Y 7 H 1 H 8 H 1 Y 2 H 8 Y Y Y 5 H 5 Y 2
    Y 3 Y 1 Y

/-- Configuration 93 (Gonthier's `cf093`): ring size 12. -/
def cf093 : Config := config% 22 H 10 H 1 Y 9 H 1 Y 7 H 1 H 8 H 1 Y 2 H 8 Y Y 5 H 1 H 1 Y H 5 Y Y Y
    1 Y

/-- Configuration 94 (Gonthier's `cf094`): ring size 12. -/
def cf094 : Config := config% 25 H 10 H 1 Y 9 H 9 H 1 Y 8 H 1 Y 6 H 1 H 1 H 8 H 8 Y Y 1 Y Y 4 H 1 Y
    3 Y 1 Y

/-- Configuration 95 (Gonthier's `cf095`): ring size 13. -/
def cf095 : Config := config% 28 H 2 H 12 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 2 H 1 H 1 Y 5 Y 3 Y 1
    Y Y Y

/-- Configuration 96 (Gonthier's `cf096`): ring size 13. -/
def cf096 : Config := config% 27 H 11 H 1 Y 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y 7 H 1 Y 7 H 7 Y 3 Y 4 Y Y
    1 Y Y

/-- Configuration 97 (Gonthier's `cf097`): ring size 12. -/
def cf097 : Config := config% 26 H 2 H 11 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 4 H 7 H 7 Y Y 2 H 1 Y 1 Y 1 Y
    Y

/-- Configuration 98 (Gonthier's `cf098`): ring size 12. -/
def cf098 : Config := config% 26 H 3 H 11 H 11 Y 9 H 1 Y 8 H 1 Y 6 H 2 H 8 Y 7 Y 1 Y 5 H 5 Y Y Y 1
    Y

/-- Configuration 99 (Gonthier's `cf099`): ring size 12. -/
def cf099 : Config := config% 18 H 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 1 Y 6 H 1 Y H 5 Y Y Y 1 Y

/-- Configuration 100 (Gonthier's `cf100`): ring size 12, symmetric. -/
def cf100 : Config := config% * 27 H 2 H 11 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 2 H 1 H 1 Y H 6 Y Y Y Y Y

/-- Configuration 101 (Gonthier's `cf101`): ring size 13. -/
def cf101 : Config := config% 31 H 3 H 12 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 8 H 1 Y 8 Y 6 Y 5 H 6 Y 3 Y Y
    3 Y 1 Y

/-- Configuration 102 (Gonthier's `cf102`): ring size 13. -/
def cf102 : Config := config% 31 H 11 H 1 Y 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y 6 H 1 H 1 Y 6 Y 3 Y 4 Y Y
    3 Y 1 Y

/-- Configuration 103 (Gonthier's `cf103`): ring size 13. -/
def cf103 : Config := config% 33 H 11 H 1 Y 10 H 1 Y 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 7 H 7 Y 3 Y 4 Y Y
    Y Y

/-- Configuration 104 (Gonthier's `cf104`): ring size 13, symmetric. -/
def cf104 : Config := config% * 31 33 H 3 H 12 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 7 H 2 H 9 Y 8 Y 5 Y 4 Y
    4 Y Y Y Y

/-- Configuration 105 (Gonthier's `cf105`): ring size 11. -/
def cf105 : Config := config% 6 H 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 1 Y 5 H 1 H 6 H 1 H 1 Y 1 Y 1 Y Y Y

/-- Configuration 106 (Gonthier's `cf106`): ring size 13. -/
def cf106 : Config := config% 33 H 2 H 12 Y 3 H 11 Y 4 H 2 H 10 Y 3 H 9 Y 6 H 1 H 1 Y 1 Y Y 2 H 1 Y
    1 Y 1 Y 1 Y

/-- Configuration 107 (Gonthier's `cf107`): ring size 13. -/
def cf107 : Config := config% 29 H 11 H 1 Y 10 H 10 H 1 Y 7 H 3 H 10 H 10 Y 8 H 9 Y 2 H 8 Y Y Y 3 H
    1 Y 1 Y 1 Y Y

/-- Configuration 108 (Gonthier's `cf108`): ring size 13. -/
def cf108 : Config := config% 23 H 11 H 1 Y 8 H 10 H 1 Y 9 H 1 Y 8 H 9 Y 2 H 8 Y Y 5 H 1 H 1 Y H 5
    Y Y Y 1 Y

/-- Configuration 109 (Gonthier's `cf109`): ring size 12. -/
def cf109 : Config := config% 6 H 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 5 H 2 H 7 Y H 1 H 1 Y 1 Y 1 Y Y
    Y

/-- Configuration 110 (Gonthier's `cf110`): ring size 14. -/
def cf110 : Config := config% 32 H 12 H 1 Y 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 7 H 8 Y 2 H 1 Y 5
    Y Y 3 Y 1 Y 1 Y

/-- Configuration 111 (Gonthier's `cf111`): ring size 10. -/
def cf111 : Config := config% 23 H 8 H 1 Y 6 H 2 H 8 Y 6 H 1 Y 5 H 1 Y 4 Y Y 3 Y Y

/-- Configuration 112 (Gonthier's `cf112`): ring size 10, symmetric. -/
def cf112 : Config := config% * 23 H 2 H 9 Y 7 H 1 Y 6 H 6 H 1 Y 6 Y 3 H 1 Y 4 Y 1 Y 2 Y

/-- Configuration 113 (Gonthier's `cf113`): ring size 10, symmetric. -/
def cf113 : Config := config% * 6 H 8 H 1 Y 3 H 8 Y 5 H 1 Y 4 H 6 Y 3 H 5 H 5 Y 3 Y Y Y

/-- Configuration 114 (Gonthier's `cf114`): ring size 11. -/
def cf114 : Config := config% 25 H 2 H 10 Y 3 H 9 Y 4 H 8 H 2 H 8 Y 3 H 7 H 7 Y Y Y Y 3 Y Y

/-- Configuration 115 (Gonthier's `cf115`): ring size 11. -/
def cf115 : Config := config% 25 H 2 H 10 Y 4 H 9 H 2 H 9 Y 3 H 8 H 8 Y Y Y 4 H 5 H 5 Y 3 Y Y Y

/-- Configuration 116 (Gonthier's `cf116`): ring size 11, symmetric. -/
def cf116 : Config := config% * 1 2 19 24 H 9 H 1 Y 3 H 9 Y 4 H 7 H 1 Y 3 H 7 Y 2 Y 3 Y 4 Y 3 Y Y

/-- Configuration 117 (Gonthier's `cf117`): ring size 10. -/
def cf117 : Config := config% 14 H 8 H 1 Y 7 H 1 Y 6 H 1 Y 6 H 6 H 6 Y 1 H 1 Y 1 Y Y 2 Y

/-- Configuration 118 (Gonthier's `cf118`): ring size 11. -/
def cf118 : Config := config% 23 H 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 6 H 1 Y 4 Y Y 2 H 1 Y 1 Y Y

/-- Configuration 119 (Gonthier's `cf119`): ring size 11. -/
def cf119 : Config := config% 6 H 9 H 1 Y 3 H 9 Y 4 H 2 H 8 Y 2 Y 4 H 6 Y 2 H 5 Y 3 Y Y Y

/-- Configuration 120 (Gonthier's `cf120`): ring size 11, symmetric. -/
def cf120 : Config := config% * 6 H 9 H 1 Y 3 H 9 Y 6 H 5 H 1 H 1 H 1 Y 2 Y 3 Y 1 Y 3 Y Y Y

/-- Configuration 121 (Gonthier's `cf121`): ring size 11. -/
def cf121 : Config := config% 28 H 3 H 9 H 1 Y 3 H 9 Y 3 H 8 Y 4 H 7 H 7 Y 3 Y 1 Y 3 Y 1 Y 2 Y

/-- Configuration 122 (Gonthier's `cf122`): ring size 11. -/
def cf122 : Config := config% 27 H 3 H 10 H 10 Y 6 H 3 H 9 H 9 Y 7 H 1 Y 7 Y 5 Y Y Y 3 Y Y

/-- Configuration 123 (Gonthier's `cf123`): ring size 11. -/
def cf123 : Config := config% 27 H 2 H 10 Y 3 H 9 Y 3 H 8 Y 3 H 1 H 1 Y 5 H 1 Y 5 Y 1 Y 2 Y 1 Y

/-- Configuration 124 (Gonthier's `cf124`): ring size 11. -/
def cf124 : Config := config% 12 13 28 H 2 H 10 Y 3 H 9 Y 3 H 8 Y 4 H 6 H 1 Y 4 Y 5 H 5 Y Y 1 Y 2 Y

/-- Configuration 125 (Gonthier's `cf125`): ring size 11. -/
def cf125 : Config := config% 26 H 3 H 10 H 10 Y 8 H 1 Y 7 H 7 H 1 Y 7 Y 5 Y 5 H 5 Y 2 Y Y 2 Y

/-- Configuration 126 (Gonthier's `cf126`): ring size 11. -/
def cf126 : Config := config% 13 H 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 5 H 1 H 1 Y 5 Y Y Y 3 Y Y

/-- Configuration 127 (Gonthier's `cf127`): ring size 12. -/
def cf127 : Config := config% 31 H 3 H 10 H 1 Y 3 H 3 H 9 H 1 Y 3 H 9 Y 2 H 1 Y 1 Y 1 Y 1 Y 3 Y Y Y

/-- Configuration 128 (Gonthier's `cf128`): ring size 12. -/
def cf128 : Config := config% 4 5 18 23 H 2 H 11 Y 3 H 10 Y 5 H 2 H 9 Y 2 H 1 Y 1 Y 1 Y 3 H 5 H 5 Y
    3 Y Y Y

/-- Configuration 129 (Gonthier's `cf129`): ring size 12. -/
def cf129 : Config := config% 26 H 2 H 11 Y 5 H 2 H 10 Y 3 H 9 Y 5 H 8 Y 3 H 7 H 7 Y Y Y Y 3 Y Y

/-- Configuration 130 (Gonthier's `cf130`): ring size 11. -/
def cf130 : Config := config% 6 H 9 H 1 Y 3 H 9 Y 3 H 8 Y 4 H 1 Y 6 H 1 Y 4 H 5 Y 1 H 1 Y 1 Y Y

/-- Configuration 131 (Gonthier's `cf131`): ring size 12. -/
def cf131 : Config := config% 29 H 2 H 11 Y 3 H 10 Y 4 H 9 H 2 H 9 Y 3 H 8 H 8 Y Y Y 3 H 5 Y 3 Y Y
    Y

/-- Configuration 132 (Gonthier's `cf132`): ring size 12. -/
def cf132 : Config := config% 32 H 4 H 9 H 1 H 1 Y 3 H 10 Y 4 H 9 H 2 H 9 Y 2 H 8 Y Y Y 2 Y 3 Y Y Y

/-- Configuration 133 (Gonthier's `cf133`): ring size 12. -/
def cf133 : Config := config% 34 H 9 H 2 H 11 Y 9 H 1 Y 7 H 1 H 8 H 1 Y 2 H 8 Y Y 6 H 1 Y 5 Y 1 Y 3
    Y Y

/-- Configuration 134 (Gonthier's `cf134`): ring size 11. -/
def cf134 : Config := config% 19 H 2 H 10 Y 4 H 9 H 2 H 9 Y 8 H 1 Y 1 Y 2 H 6 Y 2 H 1 H 1 Y 4 H 1 Y
    3 Y 1 Y

/-- Configuration 135 (Gonthier's `cf135`): ring size 11, symmetric. -/
def cf135 : Config := config% * 13 H 8 H 1 H 1 Y 3 H 9 Y 3 H 8 Y 3 H 7 Y 2 Y 2 H 1 Y 4 Y 1 Y 2 Y

/-- Configuration 136 (Gonthier's `cf136`): ring size 11. -/
def cf136 : Config := config% 14 H 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 1 Y 6 H 6 Y 1 H 1 Y 1 Y Y 2 Y

/-- Configuration 137 (Gonthier's `cf137`): ring size 12. -/
def cf137 : Config := config% 29 H 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 1 Y 6 H 6 Y 2 Y 2 Y 2 Y 1 Y

/-- Configuration 138 (Gonthier's `cf138`): ring size 12. -/
def cf138 : Config := config% 18 19 29 H 10 H 1 Y 3 H 10 Y 5 H 7 H 1 H 1 Y 3 H 8 Y 2 Y 3 Y 1 Y 3 Y
    Y Y

/-- Configuration 139 (Gonthier's `cf139`): ring size 12. -/
def cf139 : Config := config% 7 H 3 H 11 H 11 Y 8 H 2 H 10 Y 8 H 1 Y 7 H 1 Y 7 Y 5 Y Y 3 Y 2 Y 2 Y

/-- Configuration 140 (Gonthier's `cf140`): ring size 12. -/
def cf140 : Config := config% 12 13 29 H 2 H 11 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 3 H 7 Y 4 Y 5 H 5 Y Y 1
    Y 2 Y

/-- Configuration 141 (Gonthier's `cf141`): ring size 12, symmetric. -/
def cf141 : Config := config% * 29 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 3 H 2 H 8 Y 2 Y 3 Y 4 Y 4 H 4 Y 2 Y
    Y

/-- Configuration 142 (Gonthier's `cf142`): ring size 12. -/
def cf142 : Config := config% 29 H 3 H 11 H 11 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 H 7 Y 5 Y 2 Y 2 Y 2 Y 2
    Y

/-- Configuration 143 (Gonthier's `cf143`): ring size 12. -/
def cf143 : Config := config% 17 22 23 28 H 9 H 1 H 1 Y 3 H 10 Y 4 H 8 H 1 Y 3 H 8 Y 2 Y 3 Y 5 Y 4
    Y 3 Y 1 Y

/-- Configuration 144 (Gonthier's `cf144`): ring size 12. -/
def cf144 : Config := config% 14 H 2 H 11 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 4 H 7 H 7 Y 3 Y 4 Y 1 Y 2 Y 1
    Y

/-- Configuration 145 (Gonthier's `cf145`): ring size 12. -/
def cf145 : Config := config% 5 19 27 29 H 3 H 11 H 11 Y 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 7 Y 5 Y Y Y 3
    Y Y

/-- Configuration 146 (Gonthier's `cf146`): ring size 12. -/
def cf146 : Config := config% 26 H 9 H 2 H 11 Y 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 7 H 7 Y Y 3 Y 1 Y 2 Y 1
    Y

/-- Configuration 147 (Gonthier's `cf147`): ring size 12. -/
def cf147 : Config := config% 30 H 8 H 3 H 11 H 11 Y 9 H 1 Y 8 H 1 Y 6 H 1 H 1 Y 6 Y Y Y 3 Y 1 Y Y

/-- Configuration 148 (Gonthier's `cf148`): ring size 12. -/
def cf148 : Config := config% 13 H 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y 7 H 1 Y 6 H 7 Y Y Y 2 H 1 Y 1 Y Y

/-- Configuration 149 (Gonthier's `cf149`): ring size 12. -/
def cf149 : Config := config% 29 H 9 H 1 H 1 Y 3 H 10 Y 6 H 6 H 1 H 1 H 1 Y 2 Y 3 Y 1 Y 1 Y 3 Y Y Y

/-- Configuration 150 (Gonthier's `cf150`): ring size 12. -/
def cf150 : Config := config% 32 H 10 H 1 Y 9 H 1 Y 8 H 8 H 1 Y 7 H 1 Y 7 H 7 Y 5 H 6 Y 3 Y Y Y 2 Y

/-- Configuration 151 (Gonthier's `cf151`): ring size 12. -/
def cf151 : Config := config% 31 H 10 H 1 Y 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 7 H 7 H 7 Y Y Y Y 3 Y Y

/-- Configuration 152 (Gonthier's `cf152`): ring size 13. -/
def cf152 : Config := config% 4 5 22 27 H 2 H 12 Y 3 H 11 Y 4 H 2 H 10 Y 3 H 9 Y 2 H 1 Y 1 Y 1 Y 2
    H 5 Y 3 Y Y Y

/-- Configuration 153 (Gonthier's `cf153`): ring size 12. -/
def cf153 : Config := config% 32 H 3 H 11 H 11 Y 9 H 1 Y 8 H 1 Y 6 H 8 Y 6 Y 4 H 1 H 1 Y 4 Y Y 1 Y
    1 Y

/-- Configuration 154 (Gonthier's `cf154`): ring size 12. -/
def cf154 : Config := config% 29 H 9 H 2 H 11 Y 9 H 1 Y 6 H 3 H 9 H 9 Y 7 H 1 Y 5 Y 1 Y 3 Y 1 Y Y 1
    Y

/-- Configuration 155 (Gonthier's `cf155`): ring size 12. -/
def cf155 : Config := config% 26 H 4 H 11 H 11 H 11 Y 9 H 1 Y 8 H 1 Y 7 H 8 Y 5 Y 1 Y 4 H 5 Y Y 1 Y
    1 Y

/-- Configuration 156 (Gonthier's `cf156`): ring size 12. -/
def cf156 : Config := config% 29 H 4 H 11 H 11 H 11 Y 9 H 1 Y 6 H 3 H 9 H 9 Y 8 Y 5 Y 1 Y 3 Y Y 1 Y
    1 Y

/-- Configuration 157 (Gonthier's `cf157`): ring size 12. -/
def cf157 : Config := config% 6 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 5 H 1 Y 7 H 7 H 7 H 7 Y Y 1 Y 3 Y Y Y

/-- Configuration 158 (Gonthier's `cf158`): ring size 12. -/
def cf158 : Config := config% 6 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 5 H 1 Y 5 H 7 Y 3 H 1 Y 5 H 1 Y 3 Y 1 Y
    1 Y

/-- Configuration 159 (Gonthier's `cf159`): ring size 12. -/
def cf159 : Config := config% 1 2 32 H 10 H 1 Y 9 H 1 Y 8 H 1 Y 5 H 3 H 8 H 8 Y 7 H 1 Y 1 Y Y 3 Y 1
    Y 2 Y

/-- Configuration 160 (Gonthier's `cf160`): ring size 13. -/
def cf160 : Config := config% 30 H 2 H 12 Y 3 H 11 Y 3 H 2 H 10 Y 2 H 9 Y 3 H 8 H 8 Y Y Y 3 H 5 Y 3
    Y Y Y

/-- Configuration 161 (Gonthier's `cf161`): ring size 13. -/
def cf161 : Config := config% 30 H 2 H 12 Y 3 H 11 Y 4 H 2 H 10 Y 9 H 1 Y 3 H 8 H 8 Y Y Y 3 H 5 Y 3
    Y Y Y

/-- Configuration 162 (Gonthier's `cf162`): ring size 13. -/
def cf162 : Config := config% 33 H 4 H 10 H 1 H 1 Y 3 H 11 Y 3 H 2 H 10 Y 2 H 9 Y 2 H 8 Y Y Y 2 Y 3
    Y Y Y

/-- Configuration 163 (Gonthier's `cf163`): ring size 13. -/
def cf163 : Config := config% 33 H 4 H 10 H 1 H 1 Y 3 H 11 Y 4 H 2 H 10 Y 9 H 1 Y 2 H 8 Y Y Y 2 Y 3
    Y Y Y

/-- Configuration 164 (Gonthier's `cf164`): ring size 13. -/
def cf164 : Config := config% 35 H 3 H 11 H 1 Y 4 H 3 H 10 H 1 Y 3 H 10 Y 2 H 1 Y 3 H 8 Y Y 1 Y 1 Y
    3 Y Y Y

/-- Configuration 165 (Gonthier's `cf165`): ring size 13. -/
def cf165 : Config := config% 36 H 11 H 1 Y 10 H 1 Y 8 H 9 H 1 Y 8 H 1 Y 8 H 8 Y 4 H 7 Y Y 1 Y 2 H
    1 Y 3 Y 1 Y

/-- Configuration 166 (Gonthier's `cf166`): ring size 13. -/
def cf166 : Config := config% 11 12 18 19 H 10 H 2 H 12 Y 8 H 10 H 1 Y 9 H 1 Y 1 Y 8 H 1 Y 1 Y 3 H
    6 H 6 Y 5 Y 4 Y Y Y

/-- Configuration 167 (Gonthier's `cf167`): ring size 13. -/
def cf167 : Config := config% 33 H 10 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 7 H 1 H 8 H 1 Y 8 H 1 Y 1 Y 1 Y 5
    Y 4 Y Y Y

/-- Configuration 168 (Gonthier's `cf168`): ring size 13. -/
def cf168 : Config := config% 35 H 2 H 12 Y 3 H 2 H 11 Y 4 H 9 H 1 Y 4 H 1 Y 7 H 1 H 1 Y 1 Y 1 Y 4
    Y 1 Y 3 Y Y

/-- Configuration 169 (Gonthier's `cf169`): ring size 13, symmetric. -/
def cf169 : Config := config% * 11 12 18 19 H 10 H 2 H 12 Y 9 H 10 H 1 Y 9 H 1 Y 1 Y 7 H 1 H 1 Y 1
    Y 2 H 6 Y 4 Y 1 Y 3 Y Y

/-- Configuration 170 (Gonthier's `cf170`): ring size 13. -/
def cf170 : Config := config% 38 H 4 H 10 H 1 H 1 Y 3 H 11 Y 5 H 10 H 2 H 10 Y 2 H 9 Y Y 7 H 1 Y 2
    Y 4 Y Y Y Y

/-- Configuration 171 (Gonthier's `cf171`): ring size 13. -/
def cf171 : Config := config% 26 H 2 H 12 Y 4 H 2 H 11 Y 4 H 10 H 2 H 10 Y 9 H 1 Y 1 Y 1 Y 4 H 6 H
    6 Y 3 Y Y 3 Y 1 Y

/-- Configuration 172 (Gonthier's `cf172`): ring size 13. -/
def cf172 : Config := config% 34 H 2 H 12 Y 3 H 11 Y 4 H 10 H 2 H 10 Y 9 H 1 Y 1 Y 3 H 7 H 7 Y 3 H
    6 Y Y 3 Y Y Y

/-- Configuration 173 (Gonthier's `cf173`): ring size 12. -/
def cf173 : Config := config% 36 H 10 H 1 Y 9 H 9 H 1 Y 5 H 1 H 3 H 9 H 9 H 9 H 9 Y Y 1 Y Y Y 4 Y Y
    Y

/-- Configuration 174 (Gonthier's `cf174`): ring size 12. -/
def cf174 : Config := config% 36 H 10 H 1 Y 7 H 9 H 1 Y 9 H 9 H 1 H 1 Y 4 H 8 H 8 H 8 Y Y Y Y 4 Y Y
    Y

/-- Configuration 175 (Gonthier's `cf175`): ring size 12. -/
def cf175 : Config := config% 20 H 2 H 11 Y 3 H 2 H 10 Y 2 H 9 Y 8 H 1 Y 1 Y 2 H 6 Y 2 H 1 H 1 Y H
    4 Y Y 1 Y

/-- Configuration 176 (Gonthier's `cf176`): ring size 12. -/
def cf176 : Config := config% 20 H 2 H 11 Y 6 H 2 H 10 Y 3 H 1 Y 8 H 1 Y 1 Y 2 H 6 Y 2 H 1 H 1 Y 4
    H 1 Y 3 Y 1 Y

/-- Configuration 177 (Gonthier's `cf177`): ring size 12. -/
def cf177 : Config := config% 26 H 8 H 3 H 11 H 11 Y 9 H 9 H 1 Y 4 H 1 Y 7 H 1 Y 1 Y 1 Y 3 H 5 H 5
    Y 3 Y Y Y

/-- Configuration 178 (Gonthier's `cf178`): ring size 13. -/
def cf178 : Config := config% 29 H 11 H 1 Y 10 H 1 Y 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 7 H 7 Y 6 Y 4 Y Y
    1 Y Y

/-- Configuration 179 (Gonthier's `cf179`): ring size 12. -/
def cf179 : Config := config% 32 H 4 H 11 H 11 H 11 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 Y 6 H 6 Y 3 Y 3 Y Y
    1 Y

/-- Configuration 180 (Gonthier's `cf180`): ring size 13. -/
def cf180 : Config := config% 7 H 3 H 12 H 12 Y 9 H 2 H 11 Y 8 H 2 H 10 Y 8 H 1 Y 8 Y 6 Y Y 4 Y 2 Y
    3 Y Y

/-- Configuration 181 (Gonthier's `cf181`): ring size 13. -/
def cf181 : Config := config% 7 29 32 H 10 H 1 H 1 Y 4 H 10 H 1 Y 4 H 9 H 1 Y 3 H 9 Y 2 Y 3 Y 1 Y 4
    Y 3 Y 2 Y Y

/-- Configuration 182 (Gonthier's `cf182`): ring size 13. -/
def cf182 : Config := config% 27 H 10 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 H 7 Y Y 3 Y 3 Y
    Y 2 Y

/-- Configuration 183 (Gonthier's `cf183`): ring size 13. -/
def cf183 : Config := config% 16 32 H 3 H 12 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 4 Y 3 H 6 Y 2
    Y 3 Y 3 Y Y

/-- Configuration 184 (Gonthier's `cf184`): ring size 13. -/
def cf184 : Config := config% 33 H 10 H 1 H 1 Y 3 H 11 Y 3 H 2 H 10 Y 3 H 9 Y 2 Y 3 Y 6 Y 3 H 1 Y 4
    Y 2 Y Y

/-- Configuration 185 (Gonthier's `cf185`): ring size 13. -/
def cf185 : Config := config% 8 31 33 H 2 H 12 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 9 Y 4 H 8 H 8 Y 3 Y 4 Y 1
    Y 1 Y 2 Y 1 Y

/-- Configuration 186 (Gonthier's `cf186`): ring size 13. -/
def cf186 : Config := config% 14 H 2 H 12 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 3 H 1 Y 6 H 6 Y Y 1 Y
    2 Y 1 Y

/-- Configuration 187 (Gonthier's `cf187`): ring size 13. -/
def cf187 : Config := config% 25 30 33 H 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 6 H 1 H 1 Y 6 Y Y Y
    3 Y 1 Y Y

/-- Configuration 188 (Gonthier's `cf188`): ring size 13. -/
def cf188 : Config := config% 32 H 10 H 1 H 1 Y 3 H 11 Y 3 H 10 Y 5 H 7 H 1 H 1 Y 2 Y 3 Y 5 Y Y 3 Y
    1 Y 1 Y

/-- Configuration 189 (Gonthier's `cf189`): ring size 13. -/
def cf189 : Config := config% 33 H 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 6 H 2 H 8 Y 7 H 7 Y 2 Y 2 Y 3
    Y Y 2 Y

/-- Configuration 190 (Gonthier's `cf190`): ring size 13. -/
def cf190 : Config := config% 30 H 2 H 12 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 9 Y 3 H 8 Y 2 H 1 Y 6 Y 5 Y 3
    Y 1 Y 1 Y

/-- Configuration 191 (Gonthier's `cf191`): ring size 13. -/
def cf191 : Config := config% 31 H 2 H 12 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 2 H 1 H 1 Y 5 Y 1 Y 2
    Y 1 Y 1 Y

/-- Configuration 192 (Gonthier's `cf192`): ring size 13. -/
def cf192 : Config := config% 27 H 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 H 7 Y Y Y 3 Y 2
    Y 2 Y

/-- Configuration 193 (Gonthier's `cf193`): ring size 13. -/
def cf193 : Config := config% 18 21 30 33 H 11 H 1 Y 4 H 10 H 1 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 2 Y 4 Y Y
    4 Y 3 Y 2 Y Y

/-- Configuration 194 (Gonthier's `cf194`): ring size 13. -/
def cf194 : Config := config% 6 10 19 33 H 4 H 12 H 12 H 12 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 8 Y 5 Y
    1 Y 3 Y 3 Y Y 2 Y

/-- Configuration 195 (Gonthier's `cf195`): ring size 13. -/
def cf195 : Config := config% 18 H 10 H 2 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y 7 H 1 Y 5 Y 1 Y 3 Y
    1 Y Y 1 Y

/-- Configuration 196 (Gonthier's `cf196`): ring size 13. -/
def cf196 : Config := config% 32 H 4 H 12 H 12 H 12 Y 10 H 1 Y 9 H 1 Y 7 H 2 H 9 Y 8 Y 5 Y 1 Y 3 Y
    Y 1 Y 1 Y

/-- Configuration 197 (Gonthier's `cf197`): ring size 13. -/
def cf197 : Config := config% 24 H 11 H 1 Y 3 H 11 Y 3 H 10 Y 4 H 2 H 9 Y 2 Y 6 H 7 H 7 Y Y 1 Y 3 Y
    Y Y

/-- Configuration 198 (Gonthier's `cf198`): ring size 13. -/
def cf198 : Config := config% 33 H 11 H 1 Y 3 H 11 Y 3 H 10 Y 4 H 2 H 9 Y 2 Y 5 H 7 Y 4 Y 3 Y 2 H 4
    Y 2 Y Y

/-- Configuration 199 (Gonthier's `cf199`): ring size 13. -/
def cf199 : Config := config% 21 24 30 33 H 11 H 1 Y 3 H 11 Y 3 H 10 Y 6 H 6 H 1 H 1 H 1 Y 2 Y 4 Y
    4 Y Y 3 Y 1 Y 1 Y

/-- Configuration 200 (Gonthier's `cf200`): ring size 13. -/
def cf200 : Config := config% 23 H 3 H 12 H 12 Y 10 H 1 Y 7 H 3 H 10 H 10 Y 8 H 1 Y 8 Y 5 Y 1 Y Y Y
    3 Y Y

/-- Configuration 201 (Gonthier's `cf201`): ring size 13. -/
def cf201 : Config := config% 1 2 32 H 11 H 1 Y 10 H 1 Y 9 H 1 Y 6 H 3 H 9 H 9 Y 7 H 1 Y 5 Y 4 Y 1
    Y 3 Y 2 Y 1 Y

/-- Configuration 202 (Gonthier's `cf202`): ring size 11. -/
def cf202 : Config := config% 10 H 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 1 Y 5 H 1 H 2 H 6 Y H 1 Y 3 Y 1 Y 1
    Y

/-- Configuration 203 (Gonthier's `cf203`): ring size 14. -/
def cf203 : Config := config% 12 13 19 20 H 2 H 13 Y 3 H 12 Y 3 H 2 H 11 Y 3 H 10 Y Y 3 H 8 H 8 Y Y
    Y 3 H 5 Y 3 Y Y Y

/-- Configuration 204 (Gonthier's `cf204`): ring size 13. -/
def cf204 : Config := config% 36 H 11 H 1 Y 9 H 2 H 11 Y 7 H 3 H 10 H 10 Y 7 H 1 H 1 Y 7 Y 6 Y 5 Y
    1 Y 3 Y Y 2 Y

/-- Configuration 205 (Gonthier's `cf205`): ring size 13. -/
def cf205 : Config := config% 35 H 3 H 12 H 12 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 9 H 9 Y 7 Y 7 Y 6 H 6 Y Y
    3 Y 2 Y 1 Y

/-- Configuration 206 (Gonthier's `cf206`): ring size 13. -/
def cf206 : Config := config% 36 H 11 H 1 Y 10 H 1 Y 8 H 9 H 1 Y 7 H 1 H 1 Y 7 Y 5 H 1 H 1 Y 4 Y 1
    Y Y 1 Y 1 Y

/-- Configuration 207 (Gonthier's `cf207`): ring size 14. -/
def cf207 : Config := config% 18 19 25 26 H 11 H 2 H 13 Y 10 H 2 H 12 Y 10 H 10 H 1 Y 9 H 1 Y 1 Y 8
    H 1 Y 1 Y 1 Y 5 Y 4 Y Y Y

/-- Configuration 208 (Gonthier's `cf208`): ring size 13. -/
def cf208 : Config := config% 35 H 4 H 12 H 12 H 12 Y 10 H 10 H 1 Y 8 H 2 H 10 Y 9 Y 5 H 1 Y 1 Y 6
    Y 4 Y 3 Y 2 Y 1 Y

/-- Configuration 209 (Gonthier's `cf209`): ring size 13. -/
def cf209 : Config := config% 26 H 4 H 12 H 12 H 12 Y 10 H 1 Y 8 H 9 H 1 Y 9 Y 6 Y 1 Y 6 H 6 H 6 Y
    Y Y 1 Y 1 Y

/-- Configuration 210 (Gonthier's `cf210`): ring size 13. -/
def cf210 : Config := config% 35 H 11 H 1 Y 8 H 10 H 1 Y 9 H 1 Y 8 H 1 Y 6 H 8 H 8 H 8 Y Y 1 Y 4 Y
    Y Y Y

/-- Configuration 211 (Gonthier's `cf211`): ring size 13. -/
def cf211 : Config := config% 31 H 11 H 1 Y 8 H 3 H 11 H 11 Y 9 H 1 Y 8 H 1 Y 5 Y 2 H 7 Y Y Y 2 H 1
    Y 1 Y Y

/-- Configuration 212 (Gonthier's `cf212`): ring size 13. -/
def cf212 : Config := config% 35 H 5 H 9 H 1 H 1 H 1 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 2 H 1 Y 1 Y Y 3 Y
    1 Y 1 Y 2 Y

/-- Configuration 213 (Gonthier's `cf213`): ring size 14. -/
def cf213 : Config := config% 34 H 2 H 13 Y 3 H 12 Y 3 H 2 H 11 Y 3 H 10 Y 9 H 1 Y 3 H 8 H 8 Y Y Y
    3 H 5 Y 3 Y Y Y

/-- Configuration 214 (Gonthier's `cf214`): ring size 13. -/
def cf214 : Config := config% 37 H 11 H 1 Y 10 H 1 Y 8 H 9 H 1 Y 9 H 9 H 1 H 1 Y 3 H 8 H 8 Y Y Y Y
    4 Y Y Y

/-- Configuration 215 (Gonthier's `cf215`): ring size 14. -/
def cf215 : Config := config% 27 H 2 H 13 Y 4 H 2 H 12 Y 3 H 2 H 11 Y 2 H 10 Y 9 H 1 Y 1 Y 1 Y 4 H
    1 Y 5 H 1 Y 4 Y Y 1 Y

/-- Configuration 216 (Gonthier's `cf216`): ring size 14. -/
def cf216 : Config := config% 8 9 15 16 H 2 H 13 Y 3 H 2 H 12 Y 3 H 11 Y Y 4 H 9 H 9 H 9 Y Y Y 5 H
    6 H 6 Y Y 3 Y Y Y

/-- Configuration 217 (Gonthier's `cf217`): ring size 14. -/
def cf217 : Config := config% 8 9 15 16 H 12 H 1 Y 10 H 11 H 1 Y 10 H 1 Y 1 Y 7 H 1 H 1 H 1 Y 1 Y 2
    H 7 Y 4 H 1 Y 1 Y 4 Y Y Y

/-- Configuration 218 (Gonthier's `cf218`): ring size 13. -/
def cf218 : Config := config% 33 H 3 H 12 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 Y 1 Y 5 H 5 Y Y
    Y 1 Y

/-- Configuration 219 (Gonthier's `cf219`): ring size 14. -/
def cf219 : Config := config% 28 H 12 H 1 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 H 7 Y 3 Y 4
    Y Y Y 2 Y

/-- Configuration 220 (Gonthier's `cf220`): ring size 13. -/
def cf220 : Config := config% 36 H 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 5 H 3 H 8 H 8 Y 1 H 1 Y 5 Y 3
    Y 1 Y Y 2 Y

/-- Configuration 221 (Gonthier's `cf221`): ring size 14. -/
def cf221 : Config := config% 31 H 3 H 12 H 1 Y 3 H 12 Y 4 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 2 H 1 Y 1 Y
    5 Y 3 Y 1 Y 2 Y Y

/-- Configuration 222 (Gonthier's `cf222`): ring size 14. -/
def cf222 : Config := config% 34 H 2 H 13 Y 3 H 12 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 4 H 9 H 9 Y 3 Y 6 Y Y
    Y 3 Y 1 Y 1 Y

/-- Configuration 223 (Gonthier's `cf223`): ring size 14. -/
def cf223 : Config := config% 37 H 12 H 1 Y 11 H 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 8 H 8 Y 2 Y 5 H
    6 Y 2 Y 4 Y 1 Y 2 Y

/-- Configuration 224 (Gonthier's `cf224`): ring size 14. -/
def cf224 : Config := config% 36 H 12 H 1 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 8 H 8 Y 3 H 7 Y 2
    Y 4 Y Y 3 Y Y

/-- Configuration 225 (Gonthier's `cf225`): ring size 14. -/
def cf225 : Config := config% 35 H 2 H 13 Y 3 H 12 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 3 H 6 H 1 Y
    6 Y 1 Y 2 Y 1 Y 1 Y

/-- Configuration 226 (Gonthier's `cf226`): ring size 14. -/
def cf226 : Config := config% 35 37 H 12 H 1 Y 10 H 2 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y 8 H 8 Y
    6 Y 5 Y 4 Y Y 2 Y 1 Y

/-- Configuration 227 (Gonthier's `cf227`): ring size 14. -/
def cf227 : Config := config% 30 H 12 H 1 Y 10 H 2 H 12 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 8 H 8 Y Y Y
    4 Y 2 Y 3 Y Y

/-- Configuration 228 (Gonthier's `cf228`): ring size 14. -/
def cf228 : Config := config% 35 H 11 H 2 H 13 Y 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 7 H 1 H 1 Y 7 Y 7 Y
    4 Y 4 Y 3 Y Y 1 Y

/-- Configuration 229 (Gonthier's `cf229`): ring size 14. -/
def cf229 : Config := config% 36 H 3 H 13 H 13 Y 10 H 2 H 12 Y 10 H 1 Y 7 H 3 H 10 H 10 Y 9 Y 7 Y 3
    Y 4 Y 3 Y 1 Y 2 Y Y

/-- Configuration 230 (Gonthier's `cf230`): ring size 14. -/
def cf230 : Config := config% 7 H 4 H 13 H 13 H 13 Y 10 H 2 H 12 Y 9 H 2 H 11 Y 9 H 1 Y 9 Y 6 Y 1 Y
    4 Y 3 Y Y 3 Y Y

/-- Configuration 231 (Gonthier's `cf231`): ring size 14. -/
def cf231 : Config := config% 19 H 10 H 1 H 1 H 1 Y 4 H 11 H 1 Y 4 H 10 H 1 Y 3 H 10 Y 2 Y 4 Y Y 5
    Y 3 Y 1 Y 2 Y Y

/-- Configuration 232 (Gonthier's `cf232`): ring size 14. -/
def cf232 : Config := config% 11 33 37 H 2 H 13 Y 5 H 10 H 1 H 1 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 9 Y 6 Y
    1 Y 1 Y 3 Y 1 Y Y 1 Y

/-- Configuration 233 (Gonthier's `cf233`): ring size 14. -/
def cf233 : Config := config% 35 H 3 H 13 H 13 Y 11 H 1 Y 9 H 2 H 11 Y 8 H 2 H 10 Y 9 H 9 Y 6 Y 5 Y
    Y 4 Y Y Y 2 Y

/-- Configuration 234 (Gonthier's `cf234`): ring size 14. -/
def cf234 : Config := config% 6 H 2 H 13 Y 10 H 2 H 12 Y 7 H 4 H 11 H 11 H 11 Y 9 H 1 Y 9 Y 6 Y Y 5
    Y 3 Y Y 3 Y Y

/-- Configuration 235 (Gonthier's `cf235`): ring size 14. -/
def cf235 : Config := config% 32 H 12 H 1 Y 9 H 11 H 1 Y 10 H 1 Y 9 H 1 Y 9 Y 7 H 1 Y 7 H 1 Y 6 H 6
    Y Y Y 1 Y 1 Y

/-- Configuration 236 (Gonthier's `cf236`): ring size 12. -/
def cf236 : Config := config% 10 H 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 1 Y 5 H 1 H 6 H 1 H 1 Y 1 Y
    1 Y Y Y

/-- Configuration 237 (Gonthier's `cf237`): ring size 14. -/
def cf237 : Config := config% 36 H 12 H 1 Y 11 H 9 H 3 H 12 H 12 Y 10 H 1 Y 8 H 1 H 1 Y 8 Y 8 H 8 Y
    Y 5 Y 4 Y Y 3 Y Y

/-- Configuration 238 (Gonthier's `cf238`): ring size 14. -/
def cf238 : Config := config% 43 H 12 H 1 Y 11 H 11 H 1 Y 7 H 4 H 11 H 11 H 11 Y 9 H 10 Y 2 H 9 Y Y
    Y 3 H 1 Y 1 Y 1 Y 1 Y 2 Y

/-- Configuration 239 (Gonthier's `cf239`): ring size 14. -/
def cf239 : Config := config% 36 H 4 H 11 H 1 H 1 Y 3 H 2 H 12 Y 4 H 10 H 1 Y 5 H 1 Y 7 H 1 H 1 Y 1
    Y 1 Y 1 Y 4 Y Y Y Y

/-- Configuration 240 (Gonthier's `cf240`): ring size 14. -/
def cf240 : Config := config% 38 H 12 H 1 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 8 H 8 H 8 H 8 Y 2 H 1
    Y 5 Y Y 3 Y 1 Y Y

/-- Configuration 241 (Gonthier's `cf241`): ring size 14. -/
def cf241 : Config := config% 37 H 12 H 1 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 6 H 1 H 1 H 8 H 8 Y Y
    Y 2 H 1 Y 1 Y 1 Y Y

/-- Configuration 242 (Gonthier's `cf242`): ring size 11. -/
def cf242 : Config := config% 14 H 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 1 Y 5 H 1 H 1 Y H 5 Y 4 Y 1 Y 1 Y

/-- Configuration 243 (Gonthier's `cf243`): ring size 12. -/
def cf243 : Config := config% 32 H 3 H 11 H 11 Y 7 H 3 H 10 H 10 Y 7 H 2 H 9 Y 8 Y 6 Y Y 2 Y 3 Y Y
    2 Y

/-- Configuration 244 (Gonthier's `cf244`): ring size 12. -/
def cf244 : Config := config% 32 H 3 H 11 H 11 Y 7 H 3 H 10 H 10 Y 7 H 2 H 9 Y 8 Y 6 Y Y Y 3 Y 1 Y
    2 Y

/-- Configuration 245 (Gonthier's `cf245`): ring size 12. -/
def cf245 : Config := config% 30 H 10 H 1 Y 9 H 1 Y 8 H 8 H 1 Y 6 H 1 H 1 Y 6 Y 5 H 1 Y 1 Y Y 3 Y Y

/-- Configuration 246 (Gonthier's `cf246`): ring size 12. -/
def cf246 : Config := config% 1 2 30 H 2 H 11 Y 8 H 2 H 10 Y 8 H 7 H 2 H 9 Y 8 Y 4 H 1 Y 1 Y Y 3 Y
    1 Y 2 Y

/-- Configuration 247 (Gonthier's `cf247`): ring size 12. -/
def cf247 : Config := config% 6 H 10 H 1 Y 4 H 9 H 1 Y 3 H 9 Y 4 H 1 Y 4 Y Y 3 H 1 Y 4 H 1 Y 3 Y 1
    Y

/-- Configuration 248 (Gonthier's `cf248`): ring size 12, symmetric. -/
def cf248 : Config := config% * 31 H 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y 5 H 1 H 1 H 1 Y 5 Y 1 Y Y Y 3 Y
    Y

/-- Configuration 249 (Gonthier's `cf249`): ring size 13. -/
def cf249 : Config := config% 26 H 2 H 12 Y 3 H 11 Y 6 H 2 H 10 Y 2 H 1 Y 3 H 8 Y Y 1 Y 3 H 5 H 5 Y
    3 Y Y Y

/-- Configuration 250 (Gonthier's `cf250`): ring size 12. -/
def cf250 : Config := config% 20 H 8 H 1 H 1 H 1 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 2 Y 4 Y 5 H 1 Y 1 Y Y 2
    Y

/-- Configuration 251 (Gonthier's `cf251`): ring size 12. -/
def cf251 : Config := config% 18 H 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 1 Y 3 Y 3 H 1 Y H 4 Y Y 1 Y

/-- Configuration 252 (Gonthier's `cf252`): ring size 13. -/
def cf252 : Config := config% 18 H 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 H 7 H 7 Y 3 Y Y 3 Y
    1 Y 1 Y

/-- Configuration 253 (Gonthier's `cf253`): ring size 13. -/
def cf253 : Config := config% 33 H 3 H 12 H 12 Y 9 H 2 H 11 Y 9 H 1 Y 7 H 2 H 9 Y 8 Y 6 Y Y 5 Y 4 Y
    Y Y

/-- Configuration 254 (Gonthier's `cf254`): ring size 13. -/
def cf254 : Config := config% 11 12 33 H 3 H 12 H 12 Y 8 H 3 H 11 H 11 Y 9 H 1 Y 8 H 1 Y 8 Y 6 Y Y
    Y 3 Y 1 Y 2 Y

/-- Configuration 255 (Gonthier's `cf255`): ring size 13. -/
def cf255 : Config := config% 33 H 10 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 H 7 Y Y 2 Y 3 Y
    3 Y Y

/-- Configuration 256 (Gonthier's `cf256`): ring size 13. -/
def cf256 : Config := config% 31 H 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 H 7 Y Y Y 2 Y 2
    Y 2 Y

/-- Configuration 257 (Gonthier's `cf257`): ring size 13. -/
def cf257 : Config := config% 33 H 10 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 6 H 1 H 1 Y 6 Y 3 Y Y 3 Y
    1 Y 1 Y

/-- Configuration 258 (Gonthier's `cf258`): ring size 12. -/
def cf258 : Config := config% 24 H 3 H 11 H 11 Y 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 7 Y 5 Y 5 H 5 Y 2 Y Y
    2 Y

/-- Configuration 259 (Gonthier's `cf259`): ring size 13. -/
def cf259 : Config := config% 4 5 22 29 H 2 H 12 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 9 Y 4 H 8 H 8 Y 3 Y 5 Y
    1 Y 3 Y Y 1 Y

/-- Configuration 260 (Gonthier's `cf260`): ring size 13. -/
def cf260 : Config := config% 31 H 3 H 12 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 8 H 1 Y 8 Y 6 Y 5 H 1 Y 1 Y Y
    3 Y Y

/-- Configuration 261 (Gonthier's `cf261`): ring size 13. -/
def cf261 : Config := config% 15 16 33 H 10 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 4 Y 1 Y 2 H
    1 Y 1 Y Y Y

/-- Configuration 262 (Gonthier's `cf262`): ring size 13. -/
def cf262 : Config := config% 33 H 11 H 1 Y 4 H 10 H 1 Y 3 H 10 Y 3 H 2 H 9 Y 2 Y 4 Y Y 4 Y 4 H 1 Y
    3 Y 1 Y

/-- Configuration 263 (Gonthier's `cf263`): ring size 13. -/
def cf263 : Config := config% 21 26 33 H 11 H 1 Y 4 H 10 H 1 Y 3 H 10 Y 5 H 7 H 1 H 1 Y 2 Y 4 Y Y 4
    Y Y 3 Y 1 Y

/-- Configuration 264 (Gonthier's `cf264`): ring size 13, symmetric. -/
def cf264 : Config := config% * 5 30 H 2 H 12 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 5 H 8 H 8 H 8 Y 4 Y Y 4 Y
    1 Y 2 Y 1 Y

/-- Configuration 265 (Gonthier's `cf265`): ring size 13. -/
def cf265 : Config := config% 14 29 31 H 4 H 12 H 12 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y 8 Y 5 Y 1
    Y Y Y 3 Y Y

/-- Configuration 266 (Gonthier's `cf266`): ring size 13. -/
def cf266 : Config := config% 1 2 32 H 11 H 1 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 4 H 1 Y 4 Y 3 H 1 Y 5 H 1
    Y 3 Y 1 Y 1 Y

/-- Configuration 267 (Gonthier's `cf267`): ring size 13. -/
def cf267 : Config := config% 35 H 9 H 3 H 12 H 12 Y 9 H 2 H 11 Y 9 H 1 Y 7 H 1 H 1 Y 7 Y Y Y 3 Y 1
    Y 1 Y 2 Y

/-- Configuration 268 (Gonthier's `cf268`): ring size 13. -/
def cf268 : Config := config% 32 H 2 H 12 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 3 H 9 Y 3 H 1 Y 1 Y 1 Y 5 H 5
    Y 2 Y Y 2 Y

/-- Configuration 269 (Gonthier's `cf269`): ring size 13. -/
def cf269 : Config := config% 33 H 10 H 1 H 1 Y 3 H 11 Y 3 H 10 Y 5 H 1 Y 3 Y 5 H 7 H 7 H 7 Y Y 1 Y
    3 Y Y Y

/-- Configuration 270 (Gonthier's `cf270`): ring size 14. -/
def cf270 : Config := config% 33 H 12 H 1 Y 11 H 1 Y 9 H 10 H 1 Y 9 H 1 Y 9 H 9 H 9 Y 7 H 1 Y 1 Y Y
    Y 4 Y Y Y

/-- Configuration 271 (Gonthier's `cf271`): ring size 13. -/
def cf271 : Config := config% 18 19 33 H 3 H 11 H 1 Y 3 H 11 Y 3 H 3 H 9 H 1 Y 3 H 9 Y 6 H 1 Y 1 Y
    Y 3 Y 1 Y 1 Y 2 Y

/-- Configuration 272 (Gonthier's `cf272`): ring size 13. -/
def cf272 : Config := config% 31 H 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 6 H 8 Y 2 H 7 Y Y Y 2 H 1
    Y 1 Y Y

/-- Configuration 273 (Gonthier's `cf273`): ring size 13. -/
def cf273 : Config := config% 8 H 9 H 1 H 1 H 1 Y 3 H 11 Y 6 H 7 H 1 H 1 H 1 Y 2 Y 4 Y Y 1 Y 1 Y 3
    Y Y Y

/-- Configuration 274 (Gonthier's `cf274`): ring size 13. -/
def cf274 : Config := config% 36 H 2 H 12 Y 4 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 4 H 1 Y 6 H 1 H 1 Y 1 Y 1
    Y 3 Y 1 Y 2 Y

/-- Configuration 275 (Gonthier's `cf275`): ring size 13. -/
def cf275 : Config := config% 26 H 11 H 1 Y 8 H 10 H 1 Y 8 H 2 H 10 Y 9 Y 5 H 8 Y Y Y 3 H 1 Y 4 H 1
    Y 3 Y 1 Y

/-- Configuration 276 (Gonthier's `cf276`): ring size 13. -/
def cf276 : Config := config% 6 H 11 H 1 Y 3 H 11 Y 3 H 10 Y 6 H 1 Y 5 H 8 Y 4 H 7 H 7 H 7 Y Y 1 Y
    3 Y Y Y

/-- Configuration 277 (Gonthier's `cf277`): ring size 14. -/
def cf277 : Config := config% 36 H 12 H 1 Y 11 H 1 Y 10 H 10 H 1 Y 7 H 3 H 10 H 10 H 9 H 1 Y 8 Y 1
    Y 1 Y Y Y 4 Y Y Y

/-- Configuration 278 (Gonthier's `cf278`): ring size 14. -/
def cf278 : Config := config% 30 H 2 H 13 Y 3 H 12 Y 5 H 2 H 11 Y 3 H 10 H 2 H 10 Y 3 Y Y Y 1 Y 3 H
    5 H 5 Y 3 Y Y Y

/-- Configuration 279 (Gonthier's `cf279`): ring size 14. -/
def cf279 : Config := config% 40 H 4 H 11 H 1 H 1 Y 3 H 12 Y 3 H 2 H 11 Y 2 H 10 Y 9 H 1 Y 1 Y 2 H
    7 Y 2 Y Y 3 Y Y 2 Y

/-- Configuration 280 (Gonthier's `cf280`): ring size 14. -/
def cf280 : Config := config% 39 H 2 H 13 Y 3 H 2 H 12 Y 4 H 10 H 1 Y 5 H 1 Y 9 H 1 Y 7 H 1 H 1 Y 1
    Y 1 Y 4 Y 1 Y 3 Y Y

/-- Configuration 281 (Gonthier's `cf281`): ring size 14. -/
def cf281 : Config := config% 27 30 33 H 12 H 1 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 H 7 Y
    6 Y 4 Y Y 3 Y 1 Y

/-- Configuration 282 (Gonthier's `cf282`): ring size 14. -/
def cf282 : Config := config% 21 H 2 H 13 Y 4 H 11 H 1 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 2 H 8 Y 2 H 7 Y
    5 Y 5 Y Y 3 Y 1 Y

/-- Configuration 283 (Gonthier's `cf283`): ring size 14. -/
def cf283 : Config := config% 7 H 3 H 13 H 13 Y 10 H 2 H 12 Y 9 H 2 H 11 Y 8 H 2 H 10 Y 9 Y 7 Y Y 3
    Y 2 Y 2 Y 3 Y 2 Y

/-- Configuration 284 (Gonthier's `cf284`): ring size 14. -/
def cf284 : Config := config% 36 H 10 H 3 H 13 H 13 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 7 H 1 H 1 Y 7 Y Y Y
    3 Y 1 Y 1 Y 2 Y

/-- Configuration 285 (Gonthier's `cf285`): ring size 13. -/
def cf285 : Config := config% 21 H 2 H 12 Y 4 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 4 H 8 H 8 Y 3 Y 1 Y 5 H 5
    Y 2 Y Y 2 Y

/-- Configuration 286 (Gonthier's `cf286`): ring size 14. -/
def cf286 : Config := config% 31 H 2 H 13 Y 3 H 12 Y 4 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 3 H 1 Y 7 H 7 Y
    3 Y 1 Y Y Y 2 Y

/-- Configuration 287 (Gonthier's `cf287`): ring size 14. -/
def cf287 : Config := config% 28 33 37 H 12 H 1 Y 9 H 3 H 12 H 12 Y 10 H 1 Y 9 H 1 Y 7 H 1 H 1 Y 7
    Y Y Y 3 Y 2 Y 2 Y 1 Y

/-- Configuration 288 (Gonthier's `cf288`): ring size 14. -/
def cf288 : Config := config% 6 12 32 34 H 3 H 13 H 13 Y 11 H 1 Y 8 H 3 H 11 H 11 Y 8 H 2 H 10 Y 9
    Y 7 Y Y Y 3 Y 2 Y Y 2 Y

/-- Configuration 289 (Gonthier's `cf289`): ring size 14. -/
def cf289 : Config := config% 37 H 12 H 1 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 7 H 2 H 9 Y 8 H 8 H 8 Y 3 Y Y
    2 Y 3 Y Y 1 Y

/-- Configuration 290 (Gonthier's `cf290`): ring size 14. -/
def cf290 : Config := config% 27 H 12 H 1 Y 11 H 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 8 H 8 Y 7 H 7 Y
    2 Y Y 3 Y Y Y

/-- Configuration 291 (Gonthier's `cf291`): ring size 14. -/
def cf291 : Config := config% 36 H 11 H 1 H 1 Y 4 H 11 H 1 Y 3 H 11 Y 5 H 8 H 1 H 1 Y 2 Y 3 Y 2 Y 4
    Y Y 3 Y 1 Y 1 Y

/-- Configuration 292 (Gonthier's `cf292`): ring size 14. -/
def cf292 : Config := config% 18 19 37 H 3 H 13 H 13 Y 10 H 2 H 12 Y 10 H 10 H 1 Y 9 H 1 Y 9 Y 7 Y
    6 H 1 Y 1 Y Y 3 Y 1 Y 2 Y

/-- Configuration 293 (Gonthier's `cf293`): ring size 14. -/
def cf293 : Config := config% 34 H 11 H 1 H 1 Y 3 H 12 Y 3 H 11 Y 4 H 2 H 10 Y 2 Y 3 Y 4 H 7 H 7 Y
    Y 1 Y 3 Y Y Y

/-- Configuration 294 (Gonthier's `cf294`): ring size 14. -/
def cf294 : Config := config% 28 34 36 H 11 H 2 H 13 Y 10 H 2 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y
    3 Y Y 5 Y Y Y 3 Y 1 Y

/-- Configuration 295 (Gonthier's `cf295`): ring size 14. -/
def cf295 : Config := config% 33 H 10 H 1 H 1 H 1 Y 3 H 12 Y 3 H 11 Y 5 H 8 H 1 H 1 Y 2 Y 4 Y Y 5 Y
    Y 3 Y 1 Y 1 Y

/-- Configuration 296 (Gonthier's `cf296`): ring size 14. -/
def cf296 : Config := config% 31 H 2 H 13 Y 3 H 12 Y 3 H 11 Y 4 H 9 H 1 Y 2 H 1 H 1 H 1 Y 6 Y 1 Y 1
    Y 3 Y 3 Y Y 2 Y

/-- Configuration 297 (Gonthier's `cf297`): ring size 14. -/
def cf297 : Config := config% 8 9 30 37 H 2 H 13 Y 3 H 12 Y 4 H 10 H 1 Y 3 H 10 Y 4 H 8 H 1 Y 7 Y 1
    Y 1 Y 2 H 1 Y 1 Y Y Y

/-- Configuration 298 (Gonthier's `cf298`): ring size 14. -/
def cf298 : Config := config% 26 33 35 H 2 H 13 Y 3 H 12 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 2 H 1 H 1 Y 6 Y
    1 Y 1 Y Y Y 3 Y Y

/-- Configuration 299 (Gonthier's `cf299`): ring size 14. -/
def cf299 : Config := config% 13 31 37 H 12 H 1 Y 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 5 Y 2 H 7 Y
    Y Y 2 H 1 Y 1 Y Y

/-- Configuration 300 (Gonthier's `cf300`): ring size 14. -/
def cf300 : Config := config% 35 H 2 H 13 Y 4 H 11 H 1 Y 3 H 2 H 11 Y 3 H 10 Y 2 H 1 Y 7 Y 7 H 7 Y
    3 Y Y Y 3 Y Y

/-- Configuration 301 (Gonthier's `cf301`): ring size 14. -/
def cf301 : Config := config% 17 H 12 H 1 Y 8 H 4 H 12 H 12 H 12 Y 9 H 2 H 11 Y 9 H 1 Y 9 Y 4 Y Y 4
    Y Y 3 Y 1 Y 1 Y

/-- Configuration 302 (Gonthier's `cf302`): ring size 14. -/
def cf302 : Config := config% 18 19 37 H 2 H 13 Y 3 H 12 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 3 H 9 Y 2 H 8 Y
    Y 1 Y 3 Y 1 Y Y 1 Y

/-- Configuration 303 (Gonthier's `cf303`): ring size 14, symmetric. -/
def cf303 : Config := config% * 24 29 37 H 12 H 1 Y 3 H 12 Y 3 H 11 Y 7 H 6 H 1 H 1 H 1 H 1 Y 2 Y 4
    Y 1 Y 4 Y Y 3 Y 1 Y 1 Y

/-- Configuration 304 (Gonthier's `cf304`): ring size 14, symmetric. -/
def cf304 : Config := config% * 32 H 12 H 1 Y 3 H 12 Y 3 H 11 Y 3 H 10 Y 3 H 2 H 9 Y 2 Y Y 4 Y 1 H
    5 Y 1 H 1 Y 1 Y Y

/-- Configuration 305 (Gonthier's `cf305`): ring size 14. -/
def cf305 : Config := config% 37 H 2 H 13 Y 3 H 12 Y 5 H 2 H 11 Y 4 H 10 H 10 Y 3 Y 5 H 8 H 8 H 8 Y
    Y 1 Y 4 Y Y Y Y

/-- Configuration 306 (Gonthier's `cf306`): ring size 14. -/
def cf306 : Config := config% 35 H 12 H 1 Y 8 H 4 H 12 H 12 H 12 Y 10 H 1 Y 9 H 1 Y 6 Y Y 2 H 7 Y Y
    Y 2 H 1 Y 1 Y Y

/-- Configuration 307 (Gonthier's `cf307`): ring size 14. -/
def cf307 : Config := config% 36 H 2 H 13 Y 4 H 2 H 12 Y 3 H 11 Y 5 H 10 H 10 H 10 H 1 H 1 Y 2 Y Y
    Y 1 Y 2 H 5 Y 3 Y Y Y

/-- Configuration 308 (Gonthier's `cf308`): ring size 14. -/
def cf308 : Config := config% 7 H 5 H 13 H 13 H 13 H 13 Y 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 9 Y 7 H 8 Y
    Y 1 Y 4 Y Y Y Y

/-- Configuration 309 (Gonthier's `cf309`): ring size 14. -/
def cf309 : Config := config% 30 H 2 H 13 Y 3 H 12 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 2 H 1 H 1 H 8 H 8 Y
    Y 1 Y 3 Y 3 Y Y 2 Y

/-- Configuration 310 (Gonthier's `cf310`): ring size 14. -/
def cf310 : Config := config% 7 H 3 H 13 H 13 Y 9 H 3 H 12 H 12 Y 9 H 2 H 11 Y 9 H 1 Y 9 Y 6 H 8 Y
    2 Y Y 4 Y Y Y Y

/-- Configuration 311 (Gonthier's `cf311`): ring size 14. -/
def cf311 : Config := config% 34 H 2 H 13 Y 3 H 12 Y 3 H 11 Y 3 H 10 Y 5 H 7 H 1 H 1 Y H 8 Y 3 H 7
    Y Y 3 Y 3 Y Y 2 Y

/-- Configuration 312 (Gonthier's `cf312`): ring size 14. -/
def cf312 : Config := config% 31 H 12 H 1 Y 3 H 12 Y 3 H 11 Y 5 H 2 H 10 Y 2 Y 5 H 8 Y 2 H 1 H 7 H
    7 Y Y 1 Y 3 Y Y Y

/-- Configuration 313 (Gonthier's `cf313`): ring size 14. -/
def cf313 : Config := config% 42 H 2 H 13 Y 3 H 12 Y 3 H 11 Y 3 H 10 Y 6 H 1 Y 5 H 1 H 1 H 1 H 1 Y
    7 H 7 Y Y 3 Y Y 3 Y Y

/-- Configuration 314 (Gonthier's `cf314`): ring size 14. -/
def cf314 : Config := config% 33 H 2 H 13 Y 3 H 12 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 4 H 9 H 9 H 1 H 1 Y 1
    Y Y 5 Y Y 3 Y 1 Y 1 Y

/-- Configuration 315 (Gonthier's `cf315`): ring size 14. -/
def cf315 : Config := config% 42 H 12 H 1 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 9 H 9 H 9 H 2 H 9 Y 3 H 8
    Y Y 6 Y 4 Y 3 Y 2 Y Y

/-- Configuration 316 (Gonthier's `cf316`): ring size 14. -/
def cf316 : Config := config% 6 H 12 H 1 Y 3 H 12 Y 3 H 11 Y 7 H 1 Y 5 H 9 Y 5 H 8 H 8 H 8 H 8 Y 2
    H 1 Y 2 Y 3 Y 1 Y 2 Y Y

/-- Configuration 317 (Gonthier's `cf317`): ring size 14. -/
def cf317 : Config := config% 46 H 12 H 1 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 5 H 1 H 1 H 1 H 1 H 9 H 9 Y 8
    H 1 Y 1 Y 2 Y 4 Y Y 3 Y 2 Y

/-- Configuration 318 (Gonthier's `cf318`): ring size 14. -/
def cf318 : Config := config% 37 H 3 H 13 H 13 Y 10 H 2 H 12 Y 10 H 1 Y 7 H 3 H 10 H 10 Y 9 Y 7 Y Y
    6 Y 4 Y 1 Y 2 Y 1 Y

/-- Configuration 319 (Gonthier's `cf319`): ring size 14. -/
def cf319 : Config := config% 35 H 12 H 1 Y 11 H 1 Y 10 H 10 H 1 Y 9 H 1 Y 8 H 1 Y 8 H 8 Y 6 H 1 Y
    1 Y Y 2 Y 2 Y 2 Y

/-- Configuration 320 (Gonthier's `cf320`): ring size 14. -/
def cf320 : Config := config% 14 32 34 H 4 H 13 H 13 H 13 Y 11 H 1 Y 9 H 2 H 11 Y 8 H 2 H 10 Y 9 Y
    6 Y 1 Y Y Y 3 Y 1 Y 2 Y

/-- Configuration 321 (Gonthier's `cf321`): ring size 14. -/
def cf321 : Config := config% 1 2 35 H 2 H 13 Y 11 H 1 Y 10 H 1 Y 8 H 8 H 2 H 10 Y 9 Y 5 H 1 Y 7 H
    1 Y 1 Y Y 3 Y 1 Y 2 Y

/-- Configuration 322 (Gonthier's `cf322`): ring size 14. -/
def cf322 : Config := config% 32 H 12 H 1 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 8 H 8 H 8 H 8 Y 2 H 1
    Y 1 Y Y 3 Y 1 Y 1 Y

/-- Configuration 323 (Gonthier's `cf323`): ring size 14. -/
def cf323 : Config := config% 30 H 12 H 1 Y 9 H 3 H 12 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 8 H 8 Y 7 H
    7 Y 2 Y Y 3 Y Y Y

/-- Configuration 324 (Gonthier's `cf324`): ring size 9, symmetric. -/
def cf324 : Config := config% * 6 H 2 H 8 Y 6 H 1 Y 6 H 6 H 6 H 6 Y 4 Y Y Y Y

/-- Configuration 325 (Gonthier's `cf325`): ring size 10, symmetric. -/
def cf325 : Config := config% * 21 H 7 H 2 H 9 Y 7 H 6 H 2 H 8 Y 7 H 7 Y Y Y Y Y Y

/-- Configuration 326 (Gonthier's `cf326`): ring size 10, symmetric. -/
def cf326 : Config := config% * 29 H 4 H 7 H 1 H 1 Y 4 H 1 H 1 H 1 Y 1 Y 1 Y 1 Y 2 H 4 Y 2 Y 1 Y

/-- Configuration 327 (Gonthier's `cf327`): ring size 10. -/
def cf327 : Config := config% 23 H 8 H 1 Y 3 H 8 Y 5 H 5 H 1 H 1 Y 2 Y 3 Y 1 Y 1 Y 2 Y

/-- Configuration 328 (Gonthier's `cf328`): ring size 10, symmetric. -/
def cf328 : Config := config% * 0 23 H 8 H 1 Y 3 H 8 Y 4 H 6 H 1 Y 2 H 1 Y 3 Y 1 Y 3 Y Y

/-- Configuration 329 (Gonthier's `cf329`): ring size 10. -/
def cf329 : Config := config% 6 H 2 H 9 Y 7 H 1 Y 4 H 7 Y 4 H 1 Y 5 H 1 Y 4 H 1 Y 3 Y 1 Y

/-- Configuration 330 (Gonthier's `cf330`): ring size 11, symmetric. -/
def cf330 : Config := config% * 14 15 21 26 H 3 H 9 H 1 Y 3 H 2 H 9 Y 3 H 8 Y 2 H 1 Y 1 Y 1 Y 1 Y 1
    Y 2 Y

/-- Configuration 331 (Gonthier's `cf331`): ring size 11. -/
def cf331 : Config := config% 30 H 2 H 10 Y 4 H 4 H 7 H 1 H 1 Y 5 H 1 H 1 Y 1 Y 1 Y 1 Y 1 Y 2 Y 1 Y

/-- Configuration 332 (Gonthier's `cf332`): ring size 11. -/
def cf332 : Config := config% 30 H 9 H 1 Y 7 H 2 H 9 Y 6 H 1 H 7 H 1 Y 7 H 1 Y 1 Y 1 Y 1 Y 1 Y 2 Y

/-- Configuration 333 (Gonthier's `cf333`): ring size 11. -/
def cf333 : Config := config% 25 H 9 H 1 Y 7 H 1 H 8 H 1 Y 7 H 1 H 1 Y 1 Y 1 Y 4 H 1 Y 4 H 1 Y 3 Y
    1 Y

/-- Configuration 334 (Gonthier's `cf334`): ring size 11, symmetric. -/
def cf334 : Config := config% * 24 H 9 H 1 Y 3 H 9 Y 3 H 8 Y 4 H 6 H 1 Y 2 Y 3 Y 1 Y 1 Y 2 Y

/-- Configuration 335 (Gonthier's `cf335`): ring size 11. -/
def cf335 : Config := config% 6 H 2 H 10 Y 8 H 1 Y 4 H 4 H 8 H 8 H 8 Y 7 Y 5 Y Y Y 3 Y 1 Y

/-- Configuration 336 (Gonthier's `cf336`): ring size 11. -/
def cf336 : Config := config% 18 H 9 H 1 Y 7 H 2 H 9 Y 6 H 2 H 8 Y 6 H 1 Y 5 Y Y 3 Y Y 2 Y

/-- Configuration 337 (Gonthier's `cf337`): ring size 11. -/
def cf337 : Config := config% 6 H 2 H 10 Y 8 H 1 Y 6 H 2 H 8 Y 6 H 7 Y 5 Y Y 4 H 4 Y 2 Y Y

/-- Configuration 338 (Gonthier's `cf338`): ring size 11. -/
def cf338 : Config := config% 27 H 2 H 10 Y 8 H 1 Y 5 H 3 H 8 H 8 Y 7 H 7 Y 5 Y Y 2 Y 2 Y 1 Y

/-- Configuration 339 (Gonthier's `cf339`): ring size 11. -/
def cf339 : Config := config% 12 H 2 H 10 Y 4 H 8 H 1 Y 3 H 2 H 8 Y 2 Y 5 H 1 Y 5 Y 1 Y 2 Y 2 Y

/-- Configuration 340 (Gonthier's `cf340`): ring size 11. -/
def cf340 : Config := config% 6 H 2 H 10 Y 8 H 1 Y 7 H 1 Y 5 H 7 Y 5 Y 5 H 1 Y 4 H 1 Y 3 Y 1 Y

/-- Configuration 341 (Gonthier's `cf341`): ring size 11, symmetric. -/
def cf341 : Config := config% * 26 H 8 H 1 H 1 Y 3 H 9 Y 5 H 6 H 1 H 1 Y 2 Y 3 Y 1 Y 1 Y 1 Y 2 Y

/-- Configuration 342 (Gonthier's `cf342`): ring size 11. -/
def cf342 : Config := config% 12 13 28 H 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 6 H 1 Y 5 Y 4 H 5 Y Y 1 Y 2 Y

/-- Configuration 343 (Gonthier's `cf343`): ring size 12, symmetric. -/
def cf343 : Config := config% * 1 2 8 9 H 2 H 11 Y 3 H 10 Y 3 H 4 H 7 H 1 H 1 Y 6 H 1 Y 1 Y 1 Y 1 Y
    1 Y 2 Y 1 Y

/-- Configuration 344 (Gonthier's `cf344`): ring size 10. -/
def cf344 : Config := config% 6 H 2 H 9 Y 7 H 1 Y 4 H 7 Y 4 H 1 Y 4 H 1 H 1 Y H 4 Y Y 1 Y

/-- Configuration 345 (Gonthier's `cf345`): ring size 12. -/
def cf345 : Config := config% 25 H 10 H 1 Y 9 H 9 H 1 Y 7 H 2 H 9 Y 4 H 8 Y Y Y Y 4 H 1 Y 3 Y 1 Y

/-- Configuration 346 (Gonthier's `cf346`): ring size 12. -/
def cf346 : Config := config% 28 H 2 H 11 Y 4 H 2 H 10 Y 4 H 8 H 1 Y 5 H 1 H 1 Y 1 Y 1 Y 1 Y 1 Y 2
    Y 1 Y

/-- Configuration 347 (Gonthier's `cf347`): ring size 12. -/
def cf347 : Config := config% 4 5 24 29 H 2 H 11 Y 3 H 10 Y 3 H 3 H 8 H 1 Y 2 H 1 H 1 Y 1 Y 1 Y 1 Y
    1 Y 2 Y 1 Y

/-- Configuration 348 (Gonthier's `cf348`): ring size 12. -/
def cf348 : Config := config% 25 H 4 H 9 H 1 H 1 Y 3 H 2 H 10 Y 3 H 9 Y 7 H 8 Y Y Y Y 4 H 1 Y 3 Y 1
    Y

/-- Configuration 349 (Gonthier's `cf349`): ring size 11, symmetric. -/
def cf349 : Config := config% * 24 H 8 H 2 H 10 Y 8 H 6 H 3 H 9 H 9 Y 8 H 8 Y Y Y Y 4 H 4 Y 2 Y Y

/-- Configuration 350 (Gonthier's `cf350`): ring size 11. -/
def cf350 : Config := config% 18 H 8 H 2 H 10 Y 6 H 8 H 1 Y 8 H 8 Y Y Y 4 H 1 H 1 Y H 4 Y Y 1 Y

/-- Configuration 351 (Gonthier's `cf351`): ring size 12. -/
def cf351 : Config := config% 34 H 2 H 11 Y 3 H 2 H 10 Y 4 H 1 H 7 H 1 H 1 Y 2 H 8 Y 2 Y Y 1 Y 1 Y
    2 Y 1 Y

/-- Configuration 352 (Gonthier's `cf352`): ring size 12. -/
def cf352 : Config := config% 21 H 10 H 1 Y 8 H 9 H 1 Y 8 H 9 H 2 H 9 Y 8 H 1 Y 7 Y 1 Y Y 4 H 1 Y 3
    Y 1 Y

/-- Configuration 353 (Gonthier's `cf353`): ring size 12. -/
def cf353 : Config := config% 29 H 10 H 1 Y 9 H 9 H 1 Y 7 H 1 H 8 H 1 Y 8 H 1 Y 1 Y 1 Y 5 Y 4 H 4 Y
    2 Y Y

/-- Configuration 354 (Gonthier's `cf354`): ring size 12. -/
def cf354 : Config := config% 11 H 10 H 1 Y 8 H 2 H 10 Y 6 H 1 H 8 H 1 Y 8 H 1 Y 1 Y 2 H 6 Y 5 Y 3
    Y Y 2 Y

/-- Configuration 355 (Gonthier's `cf355`): ring size 11. -/
def cf355 : Config := config% 25 H 9 H 1 Y 7 H 1 H 8 H 1 Y 7 H 1 H 1 Y 1 Y 1 Y 3 H 1 H 1 Y H 4 Y Y
    1 Y

/-- Configuration 356 (Gonthier's `cf356`): ring size 12. -/
def cf356 : Config := config% 27 H 3 H 11 H 11 Y 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 7 Y 5 Y Y Y 2 Y 2 Y

/-- Configuration 357 (Gonthier's `cf357`): ring size 12. -/
def cf357 : Config := config% 12 13 29 H 10 H 1 Y 9 H 1 Y 8 H 1 Y 6 H 2 H 8 Y 6 H 1 Y 5 Y 3 Y Y 3 Y
    Y

/-- Configuration 358 (Gonthier's `cf358`): ring size 12. -/
def cf358 : Config := config% 16 17 28 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 7 Y 5 Y 4 H 5 Y 3 Y Y
    Y

/-- Configuration 359 (Gonthier's `cf359`): ring size 12. -/
def cf359 : Config := config% 19 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 6 H 2 H 8 Y 7 H 7 Y 5 Y 2 Y 2 Y 2 Y Y

/-- Configuration 360 (Gonthier's `cf360`): ring size 12. -/
def cf360 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 6 H 8 H 1 Y 8 Y 5 H 1 Y 6 H 1 Y 5 H 1 Y 4 Y Y 1
    Y

/-- Configuration 361 (Gonthier's `cf361`): ring size 12. -/
def cf361 : Config := config% 26 H 10 H 1 Y 6 H 4 H 10 H 10 H 10 Y 8 H 1 Y 7 H 1 Y 6 Y Y Y 3 Y 1 Y
    1 Y

/-- Configuration 362 (Gonthier's `cf362`): ring size 12. -/
def cf362 : Config := config% 28 H 2 H 11 Y 9 H 1 Y 7 H 2 H 9 Y 7 H 8 H 8 Y 6 Y Y 5 H 5 Y Y 2 Y Y

/-- Configuration 363 (Gonthier's `cf363`): ring size 11. -/
def cf363 : Config := config% 6 H 2 H 10 Y 8 H 1 Y 4 H 4 H 8 H 8 H 8 Y 7 Y 5 Y Y 4 H 1 Y 3 Y 1 Y

/-- Configuration 364 (Gonthier's `cf364`): ring size 12. -/
def cf364 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 6 H 3 H 9 H 9 Y 7 H 8 Y 6 Y Y 4 H 1 Y 4 Y 2 Y Y

/-- Configuration 365 (Gonthier's `cf365`): ring size 12. -/
def cf365 : Config := config% 21 H 2 H 11 Y 9 H 1 Y 8 H 6 H 3 H 9 H 9 Y 8 Y 5 H 1 Y 6 Y 1 Y 3 Y 2 Y
    Y

/-- Configuration 366 (Gonthier's `cf366`): ring size 12. -/
def cf366 : Config := config% 29 H 3 H 11 H 11 Y 9 H 1 Y 5 H 4 H 9 H 9 H 9 Y 8 Y 6 Y Y Y Y 3 Y 1 Y

/-- Configuration 367 (Gonthier's `cf367`): ring size 12. -/
def cf367 : Config := config% 32 H 10 H 1 Y 7 H 3 H 10 H 10 Y 8 H 1 Y 7 H 1 Y 7 H 7 Y Y Y Y 2 Y 2 Y

/-- Configuration 368 (Gonthier's `cf368`): ring size 11. -/
def cf368 : Config := config% 6 H 2 H 10 Y 8 H 1 Y 7 H 1 Y 5 H 7 Y 5 Y 4 H 1 H 1 Y H 4 Y Y 1 Y

/-- Configuration 369 (Gonthier's `cf369`): ring size 12. -/
def cf369 : Config := config% 31 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 5 H 8 Y 6 Y 5 H 1 H 5 H 1 Y 2 Y Y 3 Y 1
    Y

/-- Configuration 370 (Gonthier's `cf370`): ring size 12. -/
def cf370 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 7 H 2 H 9 Y 6 H 8 Y 6 Y 4 H 1 H 1 Y 1 Y Y 3 Y 1
    Y

/-- Configuration 371 (Gonthier's `cf371`): ring size 12, symmetric. -/
def cf371 : Config := config% * 4 5 24 29 H 10 H 1 Y 9 H 1 Y 8 H 6 H 3 H 9 H 9 Y 8 H 8 Y Y Y Y 4 H
    4 Y 2 Y Y

/-- Configuration 372 (Gonthier's `cf372`): ring size 12. -/
def cf372 : Config := config% 4 5 18 23 H 10 H 1 Y 9 H 1 Y 6 H 8 H 1 Y 8 H 8 Y Y Y 4 H 1 H 1 Y H 4
    Y Y 1 Y

/-- Configuration 373 (Gonthier's `cf373`): ring size 13. -/
def cf373 : Config := config% 33 H 2 H 12 Y 3 H 2 H 11 Y 3 H 2 H 10 Y 2 H 1 H 1 Y 2 H 1 Y 7 Y 1 Y 1
    Y 1 Y 2 Y 1 Y

/-- Configuration 374 (Gonthier's `cf374`): ring size 13. -/
def cf374 : Config := config% 30 H 11 H 1 Y 10 H 10 H 1 Y 8 H 9 H 1 Y 9 H 9 Y 8 H 8 Y 2 Y Y Y 4 H 1
    Y 3 Y 1 Y

/-- Configuration 375 (Gonthier's `cf375`): ring size 12. -/
def cf375 : Config := config% 37 H 2 H 11 Y 3 H 2 H 10 Y 4 H 2 H 6 H 1 H 2 H 9 Y 1 H 1 Y 1 Y Y 1 Y
    1 Y 2 Y 1 Y

/-- Configuration 376 (Gonthier's `cf376`): ring size 12. -/
def cf376 : Config := config% 21 H 10 H 1 Y 8 H 9 H 1 Y 8 H 8 H 3 H 8 H 1 Y H 8 Y Y 1 Y Y 4 H 1 Y 3
    Y 1 Y

/-- Configuration 377 (Gonthier's `cf377`): ring size 13. -/
def cf377 : Config := config% 29 H 2 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 8 H 8 H 1 Y 8 Y 6 Y Y 5 H 5 Y 2 Y
    3 Y 1 Y

/-- Configuration 378 (Gonthier's `cf378`): ring size 13. -/
def cf378 : Config := config% 18 H 11 H 1 Y 9 H 2 H 11 Y 8 H 2 H 10 Y 8 H 1 Y 7 H 1 Y 6 Y Y 3 Y 3 Y
    3 Y 1 Y

/-- Configuration 379 (Gonthier's `cf379`): ring size 13. -/
def cf379 : Config := config% 30 H 11 H 1 Y 10 H 1 Y 7 H 3 H 10 H 10 Y 8 H 1 Y 7 H 1 Y 6 Y Y Y 3 Y
    1 Y 1 Y

/-- Configuration 380 (Gonthier's `cf380`): ring size 13. -/
def cf380 : Config := config% 30 33 H 3 H 12 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 7 H 2 H 9 Y 8 Y 6 Y Y Y 3
    Y 2 Y Y

/-- Configuration 381 (Gonthier's `cf381`): ring size 13. -/
def cf381 : Config := config% 31 H 3 H 12 H 12 Y 10 H 1 Y 9 H 1 Y 6 H 3 H 9 H 9 Y 8 Y 6 Y Y Y Y 3 Y
    1 Y

/-- Configuration 382 (Gonthier's `cf382`): ring size 13. -/
def cf382 : Config := config% 25 H 2 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 6 H 3 H 9 H 9 Y 8 Y 6 Y 6 Y 4 Y 3
    Y Y Y

/-- Configuration 383 (Gonthier's `cf383`): ring size 12. -/
def cf383 : Config := config% 14 H 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 H 1 Y 5 H 1 H 1 Y H 5 Y Y Y 1
    Y

/-- Configuration 384 (Gonthier's `cf384`): ring size 13. -/
def cf384 : Config := config% 33 H 11 H 1 Y 7 H 4 H 11 H 11 H 11 Y 9 H 1 Y 8 H 1 Y 6 Y Y Y 2 H 1 Y
    1 Y 1 Y 1 Y

/-- Configuration 385 (Gonthier's `cf385`): ring size 13. -/
def cf385 : Config := config% 32 H 11 H 1 Y 7 H 4 H 11 H 11 H 11 Y 9 H 1 Y 7 H 1 H 1 Y 7 Y Y Y Y 3
    Y 1 Y 1 Y

/-- Configuration 386 (Gonthier's `cf386`): ring size 13. -/
def cf386 : Config := config% 29 H 11 H 1 Y 8 H 3 H 11 H 11 Y 8 H 2 H 10 Y 8 H 1 Y 8 H 8 Y Y Y Y 3
    Y 2 Y Y

/-- Configuration 387 (Gonthier's `cf387`): ring size 12. -/
def cf387 : Config := config% 6 H 2 H 11 Y 7 H 3 H 10 H 10 Y 6 H 3 H 9 H 9 Y 8 Y 6 H 7 Y Y 1 Y 3 Y
    2 Y Y

/-- Configuration 388 (Gonthier's `cf388`): ring size 12. -/
def cf388 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 4 H 5 H 9 H 9 H 9 H 9 Y 8 Y 5 H 7 Y 2 Y Y 3 Y 2
    Y Y

/-- Configuration 389 (Gonthier's `cf389`): ring size 12. -/
def cf389 : Config := config% 18 H 2 H 11 Y 5 H 2 H 10 Y 3 H 9 Y 2 Y 5 H 1 Y 1 Y 4 H 1 H 1 Y H 4 Y
    Y 1 Y

/-- Configuration 390 (Gonthier's `cf390`): ring size 12, symmetric. -/
def cf390 : Config := config% * 25 H 10 H 1 Y 9 H 9 H 1 Y 7 H 1 H 8 H 1 Y 2 H 8 Y Y Y 4 H 1 H 1 Y H
    4 Y Y 1 Y

/-- Configuration 391 (Gonthier's `cf391`): ring size 12, symmetric. -/
def cf391 : Config := config% * 36 H 2 H 11 Y 3 H 2 H 10 Y 6 H 9 H 7 H 1 H 1 H 1 H 1 Y 1 Y Y 1 Y 1
    Y 4 H 4 Y Y 1 Y

/-- Configuration 392 (Gonthier's `cf392`): ring size 12. -/
def cf392 : Config := config% 27 H 10 H 1 Y 9 H 7 H 3 H 10 H 10 Y 7 H 1 H 1 H 9 H 9 Y Y 1 Y Y Y 4 H
    4 Y 2 Y Y

/-- Configuration 393 (Gonthier's `cf393`): ring size 12. -/
def cf393 : Config := config% 21 H 10 H 1 Y 7 H 9 H 1 Y 7 H 1 H 1 H 9 H 9 Y Y 1 Y Y 4 H 1 H 1 Y H 4
    Y Y 1 Y

/-- Configuration 394 (Gonthier's `cf394`): ring size 14. -/
def cf394 : Config := config% 16 17 32 H 2 H 13 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 8 H 1 Y 8 Y 6 Y 5 H
    6 Y 3 Y Y 3 Y 1 Y

/-- Configuration 395 (Gonthier's `cf395`): ring size 13. -/
def cf395 : Config := config% 30 H 2 H 12 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 3 H 9 Y 2 H 1 Y 2 Y 1 Y 5 H 5
    Y Y Y 1 Y

/-- Configuration 396 (Gonthier's `cf396`): ring size 13. -/
def cf396 : Config := config% 18 H 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 H 1 Y 6 H 1 Y H 5 Y
    Y Y 1 Y

/-- Configuration 397 (Gonthier's `cf397`): ring size 13. -/
def cf397 : Config := config% 34 H 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 H 1 H 7 H 7 Y Y Y 1
    Y 1 Y 2 Y

/-- Configuration 398 (Gonthier's `cf398`): ring size 14. -/
def cf398 : Config := config% 33 H 12 H 1 Y 10 H 2 H 12 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 6 Y Y 2 H 1
    Y 4 Y 3 Y 1 Y 1 Y

/-- Configuration 399 (Gonthier's `cf399`): ring size 14. -/
def cf399 : Config := config% 18 H 12 H 1 Y 11 H 1 Y 10 H 9 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 5 H 1 Y 1 Y
    Y 3 Y 3 Y 3 Y 1 Y

/-- Configuration 400 (Gonthier's `cf400`): ring size 13. -/
def cf400 : Config := config% 26 H 11 H 1 Y 10 H 10 H 1 Y 9 H 9 H 1 Y 8 H 9 Y 2 H 8 Y Y Y 4 H 1 H 1
    Y H 4 Y Y 1 Y

/-- Configuration 401 (Gonthier's `cf401`): ring size 14. -/
def cf401 : Config := config% 6 H 2 H 13 Y 9 H 3 H 12 H 12 Y 10 H 1 Y 7 H 3 H 10 H 10 Y 9 Y 7 H 8 Y
    4 Y 4 Y Y 1 Y Y Y

/-- Configuration 402 (Gonthier's `cf402`): ring size 11. -/
def cf402 : Config := config% 27 H 2 H 10 Y 5 H 7 H 1 H 1 Y 3 H 8 Y 3 H 7 Y 3 Y 1 Y 1 Y 2 Y 1 Y

/-- Configuration 403 (Gonthier's `cf403`): ring size 11. -/
def cf403 : Config := config% 26 H 9 H 1 Y 3 H 9 Y 4 H 2 H 8 Y 2 Y 4 H 6 Y 2 H 5 Y 2 Y Y 2 Y

/-- Configuration 404 (Gonthier's `cf404`): ring size 11. -/
def cf404 : Config := config% 0 23 H 9 H 1 Y 3 H 9 Y 4 H 7 H 1 Y 3 H 7 Y 5 Y 1 Y 3 H 1 Y 3 Y 1 Y

/-- Configuration 405 (Gonthier's `cf405`): ring size 11. -/
def cf405 : Config := config% 6 H 2 H 10 Y 8 H 1 Y 4 H 8 Y 5 H 1 Y 6 H 1 Y 4 H 1 H 1 Y 3 Y 1 Y 1 Y

/-- Configuration 406 (Gonthier's `cf406`): ring size 12. -/
def cf406 : Config := config% 21 H 8 H 3 H 11 H 11 Y 7 H 9 H 1 Y 9 H 9 Y Y Y Y 4 H 1 H 1 Y 3 Y 1 Y
    1 Y

/-- Configuration 407 (Gonthier's `cf407`): ring size 12. -/
def cf407 : Config := config% 18 H 9 H 2 H 11 Y 6 H 9 H 1 Y 9 H 9 Y Y Y 6 H 1 Y 4 H 1 H 1 Y 3 Y 1 Y
    1 Y

/-- Configuration 408 (Gonthier's `cf408`): ring size 12. -/
def cf408 : Config := config% 34 H 3 H 10 H 1 Y 3 H 10 Y 5 H 9 H 2 H 9 Y 2 H 8 Y Y 6 H 1 Y 2 Y 1 Y
    2 Y 1 Y

/-- Configuration 409 (Gonthier's `cf409`): ring size 12. -/
def cf409 : Config := config% 25 H 10 H 1 Y 8 H 1 H 9 H 1 Y 8 H 1 H 1 Y 1 Y 1 Y 5 H 1 Y 4 H 1 H 1 Y
    3 Y 1 Y 1 Y

/-- Configuration 410 (Gonthier's `cf410`): ring size 12. -/
def cf410 : Config := config% 1 2 28 H 10 H 1 Y 3 H 10 Y 5 H 7 H 1 H 1 Y 3 H 8 Y 2 Y 3 Y 1 Y 1 Y 2
    Y 1 Y

/-- Configuration 411 (Gonthier's `cf411`): ring size 12. -/
def cf411 : Config := config% 27 H 2 H 11 Y 3 H 10 Y 4 H 8 H 1 Y 3 H 8 Y 3 H 7 Y 3 Y 1 Y 1 Y 2 Y 1
    Y

/-- Configuration 412 (Gonthier's `cf412`): ring size 12. -/
def cf412 : Config := config% 28 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 3 H 2 H 8 Y 2 Y 3 Y 2 H 1 Y 4 Y 1 Y 2
    Y

/-- Configuration 413 (Gonthier's `cf413`): ring size 12. -/
def cf413 : Config := config% 25 H 2 H 11 Y 6 H 7 H 1 H 1 H 1 Y 3 H 9 Y 3 H 8 Y 3 Y 1 Y 1 Y 2 Y 1 Y
    1 Y

/-- Configuration 414 (Gonthier's `cf414`): ring size 12. -/
def cf414 : Config := config% 27 H 2 H 11 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 3 H 8 Y 4 Y 1 Y 1 Y 4 H 4 Y Y 1
    Y

/-- Configuration 415 (Gonthier's `cf415`): ring size 12. -/
def cf415 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 6 H 8 H 1 Y 8 Y 5 H 1 Y 6 H 1 Y 5 H 1 Y 3 Y 1 Y
    1 Y

/-- Configuration 416 (Gonthier's `cf416`): ring size 12. -/
def cf416 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 4 H 5 H 9 H 9 H 9 H 9 Y 8 Y 6 Y Y Y 3 Y 1 Y 1 Y

/-- Configuration 417 (Gonthier's `cf417`): ring size 12. -/
def cf417 : Config := config% 31 H 3 H 11 H 11 Y 6 H 4 H 10 H 10 H 10 Y 8 H 1 Y 8 Y 6 Y Y Y 2 Y 2 Y
    1 Y

/-- Configuration 418 (Gonthier's `cf418`): ring size 12. -/
def cf418 : Config := config% 32 H 8 H 3 H 11 H 11 Y 9 H 1 Y 8 H 1 Y 6 H 1 H 1 Y 6 Y Y Y 3 Y Y 2 Y

/-- Configuration 419 (Gonthier's `cf419`): ring size 12. -/
def cf419 : Config := config% 29 H 10 H 1 Y 3 H 10 Y 4 H 2 H 9 Y 2 H 1 Y 4 H 7 Y 2 H 6 Y 3 Y Y Y 2
    Y

/-- Configuration 420 (Gonthier's `cf420`): ring size 12. -/
def cf420 : Config := config% 32 H 10 H 1 Y 8 H 2 H 10 Y 7 H 2 H 9 Y 6 H 2 H 8 Y 6 Y Y 4 Y Y Y 2 Y

/-- Configuration 421 (Gonthier's `cf421`): ring size 12. -/
def cf421 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 7 H 2 H 9 Y 6 H 8 Y 6 Y Y 4 H 5 Y 2 H 4 Y 2 Y Y

/-- Configuration 422 (Gonthier's `cf422`): ring size 12. -/
def cf422 : Config := config% 31 H 10 H 1 Y 7 H 3 H 10 H 10 Y 7 H 2 H 9 Y 7 H 1 Y 6 Y Y 3 Y Y 2 Y 1
    Y

/-- Configuration 423 (Gonthier's `cf423`): ring size 12. -/
def cf423 : Config := config% 26 H 2 H 11 Y 4 H 9 H 1 Y 3 H 9 Y 3 H 2 H 8 Y 3 Y 1 Y 3 H 1 Y 1 Y 3 Y
    1 Y

/-- Configuration 424 (Gonthier's `cf424`): ring size 11. -/
def cf424 : Config := config% 26 H 9 H 1 Y 3 H 9 Y 4 H 7 H 1 Y 2 H 1 H 1 Y 3 Y 1 Y 2 H 1 Y 1 Y Y

/-- Configuration 425 (Gonthier's `cf425`): ring size 11. -/
def cf425 : Config := config% 26 H 2 H 10 Y 4 H 8 H 1 Y 3 H 8 Y 4 H 6 H 1 Y 3 Y 1 Y 4 H 4 Y Y 1 Y

/-- Configuration 426 (Gonthier's `cf426`): ring size 12. -/
def cf426 : Config := config% 30 H 10 H 1 Y 3 H 10 Y 5 H 7 H 1 H 1 Y 3 H 8 Y 5 Y 1 Y 4 H 1 Y 3 Y 1
    Y 1 Y

/-- Configuration 427 (Gonthier's `cf427`): ring size 11. -/
def cf427 : Config := config% 28 H 9 H 1 Y 3 H 9 Y 4 H 2 H 8 Y 2 Y 5 H 6 H 6 Y 1 H 1 Y 1 Y Y 2 Y

/-- Configuration 428 (Gonthier's `cf428`): ring size 12. -/
def cf428 : Config := config% 19 H 2 H 11 Y 3 H 2 H 10 Y 4 H 8 H 1 Y 3 H 8 Y 4 H 7 Y 2 Y Y 3 Y 1 Y
    Y

/-- Configuration 429 (Gonthier's `cf429`): ring size 12. -/
def cf429 : Config := config% 27 H 10 H 1 Y 3 H 10 Y 3 H 2 H 9 Y 3 H 1 Y 4 H 7 Y 2 Y Y 2 H 1 Y 1 Y
    Y

/-- Configuration 430 (Gonthier's `cf430`): ring size 12. -/
def cf430 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 5 H 8 Y 6 Y 6 H 1 Y 4 H 1 H 1 Y 3 Y 1 Y
    1 Y

/-- Configuration 431 (Gonthier's `cf431`): ring size 12. -/
def cf431 : Config := config% 30 H 2 H 11 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 4 H 8 H 8 Y 3 Y 1 Y 1 Y 1 Y 2 Y
    1 Y

/-- Configuration 432 (Gonthier's `cf432`): ring size 12. -/
def cf432 : Config := config% 31 H 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y 7 H 7 H 1 Y 6 Y 4 H 6 Y Y 1 Y 2 Y
    1 Y

/-- Configuration 433 (Gonthier's `cf433`): ring size 12. -/
def cf433 : Config := config% 6 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 3 H 1 Y 3 Y 4 H 1 Y H 4 Y Y 1 Y

/-- Configuration 434 (Gonthier's `cf434`): ring size 12. -/
def cf434 : Config := config% 1 2 9 22 H 2 H 11 Y 3 H 10 Y 3 H 9 Y 4 H 2 H 8 Y 3 Y 3 H 1 H 1 Y 1 Y
    Y 3 Y 1 Y

/-- Configuration 435 (Gonthier's `cf435`): ring size 12. -/
def cf435 : Config := config% 11 12 30 H 9 H 2 H 11 Y 9 H 9 H 1 Y 8 H 1 Y 7 H 1 Y 4 H 1 Y 1 Y Y 3 Y
    Y 2 Y

/-- Configuration 436 (Gonthier's `cf436`): ring size 13. -/
def cf436 : Config := config% 22 H 10 H 2 H 12 Y 8 H 10 H 1 Y 9 H 1 Y 9 H 9 Y Y Y 6 H 1 Y 5 H 1 Y 3
    Y 1 Y 1 Y

/-- Configuration 437 (Gonthier's `cf437`): ring size 13. -/
def cf437 : Config := config% 28 H 10 H 2 H 12 Y 10 H 8 H 3 H 11 H 11 Y 9 H 1 Y 9 H 9 Y Y Y Y Y 3 Y
    1 Y 1 Y

/-- Configuration 438 (Gonthier's `cf438`): ring size 13. -/
def cf438 : Config := config% 25 H 11 H 1 Y 10 H 10 H 1 Y 8 H 2 H 10 Y 4 H 9 Y Y Y Y 4 H 1 H 1 Y 3
    Y 1 Y 1 Y

/-- Configuration 439 (Gonthier's `cf439`): ring size 13. -/
def cf439 : Config := config% 35 H 3 H 11 H 1 Y 3 H 11 Y 5 H 2 H 10 Y 9 H 1 Y 2 H 8 Y Y 6 H 1 Y 2 Y
    1 Y 2 Y 1 Y

/-- Configuration 440 (Gonthier's `cf440`): ring size 13. -/
def cf440 : Config := config% 12 28 32 35 H 10 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 7 H 1 H 8 H 1 Y 8 H 1 Y
    1 Y 1 Y 5 Y 2 Y 2 Y 1 Y

/-- Configuration 441 (Gonthier's `cf441`): ring size 13. -/
def cf441 : Config := config% 29 H 11 H 1 Y 10 H 1 Y 8 H 1 H 9 H 1 Y 8 H 1 H 1 Y 1 Y 1 Y 5 H 1 Y 5
    H 1 Y 3 Y 1 Y 1 Y

/-- Configuration 442 (Gonthier's `cf442`): ring size 12. -/
def cf442 : Config := config% 32 H 2 H 11 Y 5 H 8 H 1 H 1 Y 4 H 9 H 2 H 9 Y 2 H 8 Y Y Y 2 Y 2 H 1 Y
    1 Y Y

/-- Configuration 443 (Gonthier's `cf443`): ring size 12. -/
def cf443 : Config := config% 35 H 2 H 11 Y 3 H 10 Y 6 H 9 H 2 H 9 Y 2 H 8 Y Y 5 H 1 H 1 Y 2 Y 4 H
    4 Y Y 1 Y

/-- Configuration 444 (Gonthier's `cf444`): ring size 13. -/
def cf444 : Config := config% 6 H 11 H 1 Y 3 H 11 Y 6 H 7 H 1 H 1 H 1 Y 3 H 9 Y 2 Y 3 Y 1 Y 1 Y 2 Y
    1 Y 1 Y

/-- Configuration 445 (Gonthier's `cf445`): ring size 13. -/
def cf445 : Config := config% 23 H 2 H 12 Y 10 H 1 Y 6 H 4 H 10 H 10 H 10 Y 8 H 1 Y 8 Y 6 Y Y Y 3 Y
    1 Y 1 Y

/-- Configuration 446 (Gonthier's `cf446`): ring size 13. -/
def cf446 : Config := config% 8 H 10 H 1 H 1 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 3 H 9 Y 2 Y 3 Y 1 Y 1 Y 3 Y
    3 Y 2 Y

/-- Configuration 447 (Gonthier's `cf447`): ring size 13. -/
def cf447 : Config := config% 8 9 30 32 H 11 H 1 Y 9 H 2 H 11 Y 8 H 2 H 10 Y 8 H 1 Y 7 H 1 Y 6 Y Y
    4 Y Y Y 2 Y

/-- Configuration 448 (Gonthier's `cf448`): ring size 13. -/
def cf448 : Config := config% 32 H 2 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 8 H 8 H 1 Y 8 Y 6 Y Y 3 Y 2 H 1 Y
    3 Y 1 Y

/-- Configuration 449 (Gonthier's `cf449`): ring size 13. -/
def cf449 : Config := config% 33 H 11 H 1 Y 3 H 11 Y 5 H 8 H 1 H 1 Y 4 H 8 H 1 Y 2 Y 3 Y 1 Y 2 Y 2
    Y 3 Y 2 Y

/-- Configuration 450 (Gonthier's `cf450`): ring size 13. -/
def cf450 : Config := config% 30 H 2 H 12 Y 10 H 1 Y 7 H 3 H 10 H 10 Y 8 H 1 Y 8 H 8 Y 6 Y Y 2 Y 2
    Y 1 Y 1 Y

/-- Configuration 451 (Gonthier's `cf451`): ring size 12. -/
def cf451 : Config := config% 27 H 10 H 1 Y 3 H 10 Y 4 H 8 H 1 Y 4 H 7 H 1 Y 2 Y 3 Y 1 Y 2 H 1 Y 1
    Y Y

/-- Configuration 452 (Gonthier's `cf452`): ring size 12. -/
def cf452 : Config := config% 0 27 H 2 H 11 Y 4 H 9 H 1 Y 3 H 9 Y 3 H 8 Y 3 H 7 Y 3 Y 1 Y 4 H 4 Y Y
    1 Y

/-- Configuration 453 (Gonthier's `cf453`): ring size 12. -/
def cf453 : Config := config% 27 H 10 H 1 Y 3 H 10 Y 4 H 8 H 1 Y 3 H 8 Y 2 H 1 Y 3 Y 1 Y 3 H 1 Y 3
    Y 1 Y

/-- Configuration 454 (Gonthier's `cf454`): ring size 13. -/
def cf454 : Config := config% 15 30 33 H 2 H 12 Y 3 H 11 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 3 H 8 Y 3 Y 1 Y
    1 Y 2 Y 1 Y 1 Y

/-- Configuration 455 (Gonthier's `cf455`): ring size 13. -/
def cf455 : Config := config% 27 H 2 H 12 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 9 Y 3 H 8 Y 4 Y 1 Y 1 Y 4 H 4
    Y Y 1 Y

/-- Configuration 456 (Gonthier's `cf456`): ring size 13. -/
def cf456 : Config := config% 31 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 7 H 8 H 1 Y 8 Y 6 Y 6 H 1 Y 5 H 1 Y 3
    Y 1 Y 1 Y

/-- Configuration 457 (Gonthier's `cf457`): ring size 13. -/
def cf457 : Config := config% 30 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 5 H 4 H 9 H 9 H 9 Y 8 Y 6 Y Y Y 3 Y 1
    Y 1 Y

/-- Configuration 458 (Gonthier's `cf458`): ring size 13. -/
def cf458 : Config := config% 30 H 10 H 1 H 1 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 9 Y 2 H 1 Y 3 Y 1 Y 1 Y 4
    Y 3 Y 1 Y

/-- Configuration 459 (Gonthier's `cf459`): ring size 13. -/
def cf459 : Config := config% 31 H 10 H 1 H 1 Y 3 H 11 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 2 Y 3 Y 1 Y 1 Y 1
    Y 2 Y 1 Y

/-- Configuration 460 (Gonthier's `cf460`): ring size 13. -/
def cf460 : Config := config% 16 17 32 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 6 H 8 Y 6 Y 4 H 6 Y 2 H
    5 Y 3 Y Y Y

/-- Configuration 461 (Gonthier's `cf461`): ring size 13. -/
def cf461 : Config := config% 31 H 2 H 12 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 9 Y 4 H 8 H 8 Y 3 Y 1 Y 1 Y 1
    Y 2 Y 1 Y

/-- Configuration 462 (Gonthier's `cf462`): ring size 12. -/
def cf462 : Config := config% 16 17 32 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 7 H 7 H 7 Y 5 Y 4 H 5 Y Y
    1 Y 2 Y

/-- Configuration 463 (Gonthier's `cf463`): ring size 12. -/
def cf463 : Config := config% 12 13 32 H 10 H 1 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 5 H 2 H 7 Y 5 Y 2 H 1 Y 1
    Y Y 2 Y

/-- Configuration 464 (Gonthier's `cf464`): ring size 13. -/
def cf464 : Config := config% 1 2 32 H 11 H 1 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 2 H 9 Y 2 Y 3 Y 3 H 6 Y Y
    1 Y 2 Y 1 Y

/-- Configuration 465 (Gonthier's `cf465`): ring size 12. -/
def cf465 : Config := config% 26 H 10 H 1 Y 3 H 10 Y 5 H 7 H 1 H 1 Y 3 H 8 Y 2 Y 3 Y 2 H 5 Y 2 Y Y
    2 Y

/-- Configuration 466 (Gonthier's `cf466`): ring size 13. -/
def cf466 : Config := config% 23 H 2 H 12 Y 4 H 10 H 1 Y 3 H 10 Y 4 H 8 H 1 Y 3 H 8 Y 3 Y 5 Y 1 Y 3
    Y Y 2 Y

/-- Configuration 467 (Gonthier's `cf467`): ring size 13. -/
def cf467 : Config := config% 32 H 2 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y 7 H 8 Y 6 Y 4 H 6 Y Y 1 Y
    2 Y 1 Y

/-- Configuration 468 (Gonthier's `cf468`): ring size 13. -/
def cf468 : Config := config% 33 H 11 H 1 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 4 H 1 Y 3 Y 4 H 6 H 6 Y 3 Y 1
    Y Y Y

/-- Configuration 469 (Gonthier's `cf469`): ring size 13. -/
def cf469 : Config := config% 1 2 13 23 H 11 H 1 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 4 H 1 Y 3 Y 3 H 1 H 1
    Y 1 Y Y 3 Y 1 Y

/-- Configuration 470 (Gonthier's `cf470`): ring size 13. -/
def cf470 : Config := config% 11 12 33 H 10 H 2 H 12 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 5 Y 1 Y
    3 Y Y 3 Y Y

/-- Configuration 471 (Gonthier's `cf471`): ring size 13. -/
def cf471 : Config := config% 19 20 33 H 11 H 1 Y 4 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 3 H 1 Y 4 Y Y 3 H 1
    Y 1 Y Y Y

/-- Configuration 472 (Gonthier's `cf472`): ring size 13. -/
def cf472 : Config := config% 33 H 2 H 12 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 2 H 1 H 1 H 1 Y 6 Y 1 Y 1 Y 3
    Y Y 1 Y 1 Y

/-- Configuration 473 (Gonthier's `cf473`): ring size 13. -/
def cf473 : Config := config% 18 H 11 H 1 Y 7 H 10 H 1 Y 9 H 1 Y 9 Y 7 H 8 H 8 H 8 H 8 Y Y 1 Y 4 Y
    Y Y Y

/-- Configuration 474 (Gonthier's `cf474`): ring size 13. -/
def cf474 : Config := config% 21 H 2 H 12 Y 10 H 1 Y 9 H 6 H 4 H 10 H 10 H 10 Y 9 Y 6 H 1 Y 7 Y 1 Y
    3 Y 1 Y 2 Y Y

/-- Configuration 475 (Gonthier's `cf475`): ring size 13. -/
def cf475 : Config := config% 8 33 36 H 9 H 3 H 12 H 12 Y 10 H 1 Y 9 H 9 H 1 Y 8 H 1 Y 3 H 8 Y 3 Y
    Y Y 3 Y 1 Y Y

/-- Configuration 476 (Gonthier's `cf476`): ring size 13. -/
def cf476 : Config := config% 33 H 3 H 12 H 12 Y 10 H 1 Y 5 H 5 H 10 H 10 H 10 H 10 Y 9 Y 7 Y Y Y Y
    3 Y 1 Y 1 Y

/-- Configuration 477 (Gonthier's `cf477`): ring size 13. -/
def cf477 : Config := config% 33 36 H 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 7 H 1 H 1 Y 7 Y 4 H 7 Y Y 1
    Y 2 Y 2 Y Y

/-- Configuration 478 (Gonthier's `cf478`): ring size 13. -/
def cf478 : Config := config% 30 32 36 H 2 H 12 Y 4 H 10 H 1 Y 3 H 10 Y 4 H 9 H 9 Y 8 Y 5 H 7 H 7 Y
    Y 1 Y 2 Y 1 Y 1 Y

/-- Configuration 479 (Gonthier's `cf479`): ring size 13. -/
def cf479 : Config := config% 15 16 33 H 11 H 1 Y 4 H 10 H 1 Y 3 H 3 H 9 H 1 Y 2 H 1 Y 5 H 8 Y Y 1
    Y 3 Y 1 Y 3 Y 2 Y

/-- Configuration 480 (Gonthier's `cf480`): ring size 13. -/
def cf480 : Config := config% 20 24 36 H 2 H 12 Y 9 H 2 H 11 Y 9 H 7 H 3 H 10 H 10 Y 9 Y 5 H 1 Y 1
    Y Y 3 Y 1 Y 2 Y Y

/-- Configuration 481 (Gonthier's `cf481`): ring size 13. -/
def cf481 : Config := config% 35 H 11 H 1 Y 10 H 1 Y 9 H 1 Y 5 H 1 H 1 H 1 H 1 Y 5 H 1 Y 1 Y Y 3 Y
    Y 3 Y Y

/-- Configuration 482 (Gonthier's `cf482`): ring size 12. -/
def cf482 : Config := config% 30 H 10 H 1 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 3 H 1 Y 3 H 1 Y 1 Y Y 2 H 1 Y 1
    Y Y

/-- Configuration 483 (Gonthier's `cf483`): ring size 13. -/
def cf483 : Config := config% 32 H 9 H 1 H 1 H 1 Y 3 H 11 Y 6 H 7 H 1 H 1 H 1 Y 2 Y 4 Y Y 5 Y 1 Y Y
    Y Y

/-- Configuration 484 (Gonthier's `cf484`): ring size 12. -/
def cf484 : Config := config% 23 H 10 H 1 Y 8 H 9 H 1 Y 7 H 2 H 9 Y 8 Y 3 Y Y 3 H 5 H 1 H 1 Y 1 Y Y
    Y

/-- Configuration 485 (Gonthier's `cf485`): ring size 12. -/
def cf485 : Config := config% 30 H 8 H 3 H 11 H 11 Y 9 H 9 H 1 Y 8 H 1 Y 8 Y 4 H 7 Y Y 1 Y 2 H 1 Y
    1 Y Y

/-- Configuration 486 (Gonthier's `cf486`): ring size 14. -/
def cf486 : Config := config% 36 H 11 H 2 H 13 Y 8 H 11 H 1 Y 10 H 1 Y 10 H 10 Y Y Y 6 H 1 H 1 Y 5
    H 1 Y 1 Y 3 Y 1 Y 1 Y

/-- Configuration 487 (Gonthier's `cf487`): ring size 14. -/
def cf487 : Config := config% 36 H 9 H 4 H 13 H 13 H 13 Y 11 H 1 Y 10 H 10 H 1 Y 10 H 1 Y 9 H 1 Y 1
    Y 1 Y 6 Y Y 3 Y 1 Y 1 Y

/-- Configuration 488 (Gonthier's `cf488`): ring size 14. -/
def cf488 : Config := config% 10 11 40 H 10 H 3 H 13 H 13 Y 11 H 1 Y 10 H 1 Y 8 H 1 H 9 H 1 Y 9 H 1
    Y 1 Y 1 Y 6 Y Y 3 Y 1 Y 1 Y

/-- Configuration 489 (Gonthier's `cf489`): ring size 14. -/
def cf489 : Config := config% 8 31 35 37 H 11 H 2 H 13 Y 11 H 1 Y 9 H 2 H 11 Y 8 H 1 H 9 H 1 Y 9 H
    1 Y 1 Y 1 Y 6 Y 2 Y 2 Y 1 Y 1 Y

/-- Configuration 490 (Gonthier's `cf490`): ring size 14. -/
def cf490 : Config := config% 19 H 2 H 13 Y 4 H 2 H 12 Y 4 H 10 H 1 Y 4 H 1 Y 8 H 1 H 1 Y 1 Y 2 H 7
    Y 2 Y Y 3 Y 1 Y Y

/-- Configuration 491 (Gonthier's `cf491`): ring size 12. -/
def cf491 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 5 H 8 Y 4 H 2 H 7 Y H 1 Y 4 H 5 Y 3 H 4
    Y Y 1 Y

/-- Configuration 492 (Gonthier's `cf492`): ring size 13. -/
def cf492 : Config := config% 34 H 9 H 1 H 1 H 1 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 2 H 1 Y 2 H 1 Y 4 Y 1
    Y 3 Y 1 Y Y

/-- Configuration 493 (Gonthier's `cf493`): ring size 14. -/
def cf493 : Config := config% 26 27 37 H 10 H 3 H 13 H 13 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 8 H 8
    Y Y Y 4 Y 2 Y 3 Y Y

/-- Configuration 494 (Gonthier's `cf494`): ring size 14. -/
def cf494 : Config := config% 37 H 2 H 13 Y 3 H 12 Y 3 H 11 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 2 H 8 Y 2 Y 3
    Y 1 Y 2 Y Y 2 Y

/-- Configuration 495 (Gonthier's `cf495`): ring size 14. -/
def cf495 : Config := config% 37 H 12 H 1 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 6 H 3 H 9 H 9 Y 8 H 8 Y 2 Y 3
    Y Y 3 Y Y 2 Y

/-- Configuration 496 (Gonthier's `cf496`): ring size 14. -/
def cf496 : Config := config% 35 H 2 H 13 Y 3 H 12 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 2 H 1 H 1 H 1 Y 5 Y
    1 Y 1 Y 2 Y 1 Y 1 Y

/-- Configuration 497 (Gonthier's `cf497`): ring size 14. -/
def cf497 : Config := config% 8 H 11 H 1 H 1 Y 5 H 10 H 1 H 1 Y 4 H 10 H 1 Y 3 H 10 Y 2 Y 3 Y 1 Y 1
    Y 3 Y 4 Y 2 Y 1 Y

/-- Configuration 498 (Gonthier's `cf498`): ring size 14. -/
def cf498 : Config := config% 29 34 36 H 3 H 12 H 1 Y 3 H 12 Y 3 H 11 Y 3 H 10 Y 4 H 8 H 1 Y 2 H 1
    Y 1 Y 6 Y 5 Y 3 Y 1 Y 2 Y

/-- Configuration 499 (Gonthier's `cf499`): ring size 14. -/
def cf499 : Config := config% 36 H 11 H 1 H 1 Y 5 H 10 H 1 H 1 Y 3 H 11 Y 4 H 9 H 1 Y 2 Y 3 Y 1 Y 6
    Y 3 Y 3 Y 3 Y 1 Y

/-- Configuration 500 (Gonthier's `cf500`): ring size 14. -/
def cf500 : Config := config% 34 37 H 12 H 1 Y 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 9 H 9 Y 3 H 8 Y 3
    Y Y Y 4 Y Y Y

/-- Configuration 501 (Gonthier's `cf501`): ring size 14. -/
def cf501 : Config := config% 33 H 12 H 1 Y 11 H 1 Y 8 H 3 H 11 H 11 Y 8 H 2 H 10 Y 8 H 1 Y 7 Y Y Y
    3 Y 1 Y 1 Y 1 Y

/-- Configuration 502 (Gonthier's `cf502`): ring size 14. -/
def cf502 : Config := config% 34 H 11 H 1 H 1 Y 3 H 12 Y 6 H 8 H 1 H 1 H 1 Y 3 H 10 Y 2 Y 3 Y 1 Y 1
    Y 1 Y 2 Y 1 Y 1 Y

/-- Configuration 503 (Gonthier's `cf503`): ring size 14. -/
def cf503 : Config := config% 34 H 3 H 13 H 13 Y 11 H 1 Y 7 H 4 H 11 H 11 H 11 Y 9 H 1 Y 9 Y 7 Y Y
    Y Y 3 Y 1 Y 1 Y

/-- Configuration 504 (Gonthier's `cf504`): ring size 14. -/
def cf504 : Config := config% 35 H 11 H 1 H 1 Y 3 H 12 Y 3 H 11 Y 3 H 3 H 9 H 1 Y 2 Y 3 Y 3 H 1 Y 5
    Y 1 Y 1 Y 2 Y 1 Y

/-- Configuration 505 (Gonthier's `cf505`): ring size 14. -/
def cf505 : Config := config% 8 H 11 H 1 H 1 Y 4 H 11 H 1 Y 3 H 2 H 11 Y 3 H 10 Y 2 Y 3 Y 3 H 7 Y Y
    1 Y 3 Y 3 Y 2 Y

/-- Configuration 506 (Gonthier's `cf506`): ring size 14. -/
def cf506 : Config := config% 36 H 2 H 13 Y 4 H 11 H 1 Y 3 H 11 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 3 Y 2 Y 4
    Y Y 3 Y 3 Y Y

/-- Configuration 507 (Gonthier's `cf507`): ring size 14. -/
def cf507 : Config := config% 37 H 11 H 1 H 1 Y 3 H 12 Y 3 H 11 Y 3 H 3 H 9 H 1 Y 2 Y 3 Y 3 H 7 Y 4
    Y 1 Y Y Y Y

/-- Configuration 508 (Gonthier's `cf508`): ring size 12. -/
def cf508 : Config := config% 6 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 3 H 1 Y 3 Y 3 H 2 H 5 Y H 1 Y 3
    Y 1 Y

/-- Configuration 509 (Gonthier's `cf509`): ring size 14. -/
def cf509 : Config := config% 35 H 12 H 1 Y 3 H 12 Y 4 H 10 H 1 Y 3 H 10 Y 4 H 1 Y 3 Y 4 H 1 H 1 Y
    1 Y Y 3 Y 1 Y 1 Y

/-- Configuration 510 (Gonthier's `cf510`): ring size 14. -/
def cf510 : Config := config% 8 9 30 37 H 12 H 1 Y 11 H 10 H 2 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 9 Y 4 Y
    Y Y 3 H 1 Y 1 Y Y Y

/-- Configuration 511 (Gonthier's `cf511`): ring size 14. -/
def cf511 : Config := config% 21 25 37 H 2 H 13 Y 11 H 1 Y 10 H 1 Y 9 H 7 H 3 H 10 H 10 Y 9 Y 5 H 1
    Y 1 Y Y 3 Y 1 Y 2 Y Y

/-- Configuration 512 (Gonthier's `cf512`): ring size 13. -/
def cf512 : Config := config% 31 H 10 H 2 H 12 Y 10 H 1 Y 9 H 9 H 1 Y 8 H 1 Y 8 Y 4 H 7 Y Y 1 Y 3 H
    1 Y 3 Y 1 Y

/-- Configuration 513 (Gonthier's `cf513`): ring size 14. -/
def cf513 : Config := config% 37 39 H 2 H 13 Y 4 H 11 H 1 Y 3 H 11 Y 5 H 8 H 1 H 1 Y 3 H 1 Y 8 H 8
    Y Y 1 Y 4 Y 4 Y 1 Y 2 Y

/-- Configuration 514 (Gonthier's `cf514`): ring size 13. -/
def cf514 : Config := config% 36 H 2 H 12 Y 5 H 9 H 1 H 1 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 4 H 1 Y 7 Y 1 Y
    4 Y Y 1 Y Y

/-- Configuration 515 (Gonthier's `cf515`): ring size 13. -/
def cf515 : Config := config% 34 H 2 H 12 Y 3 H 11 Y 4 H 2 H 10 Y 3 H 9 Y 6 H 1 H 8 H 8 Y Y 1 Y 1 Y
    4 H 4 Y Y 1 Y

/-- Configuration 516 (Gonthier's `cf516`): ring size 14. -/
def cf516 : Config := config% 37 H 12 H 1 Y 11 H 1 Y 10 H 8 H 3 H 11 H 11 Y 2 H 10 Y 8 H 1 H 1 Y 1
    Y 1 Y 1 Y 4 H 1 Y 3 Y 1 Y 1 Y

/-- Configuration 517 (Gonthier's `cf517`): ring size 14. -/
def cf517 : Config := config% 37 H 12 H 1 Y 11 H 1 Y 8 H 10 H 1 Y 2 H 1 H 10 H 10 Y 8 H 1 H 1 Y 1 Y
    1 Y 1 Y 4 H 1 Y 3 Y 1 Y 1 Y

/-- Configuration 518 (Gonthier's `cf518`): ring size 13. -/
def cf518 : Config := config% 25 H 11 H 1 Y 9 H 10 H 1 Y 8 H 1 H 9 H 1 Y 2 H 9 Y Y Y 4 H 1 H 1 H 1
    Y H 5 Y 4 Y 1 Y 1 Y

/-- Configuration 519 (Gonthier's `cf519`): ring size 14. -/
def cf519 : Config := config% 6 H 12 H 1 Y 3 H 12 Y 7 H 7 H 1 H 1 H 1 H 1 Y 3 H 10 Y 2 Y 4 H 1 Y 7
    Y 1 Y 3 Y 4 Y 2 Y 1 Y

/-- Configuration 520 (Gonthier's `cf520`): ring size 13. -/
def cf520 : Config := config% 1 2 31 H 2 H 12 Y 10 H 1 Y 7 H 3 H 10 H 10 Y 7 H 2 H 9 Y 8 Y 6 Y Y Y
    3 Y 1 Y 1 Y

/-- Configuration 521 (Gonthier's `cf521`): ring size 13. -/
def cf521 : Config := config% 2 31 H 2 H 12 Y 10 H 1 Y 7 H 3 H 10 H 10 Y 7 H 2 H 9 Y 8 Y 6 Y Y 2 Y
    3 Y Y 1 Y

/-- Configuration 522 (Gonthier's `cf522`): ring size 13. -/
def cf522 : Config := config% 31 H 2 H 12 Y 3 H 11 Y 3 H 10 Y 3 H 2 H 9 Y 3 H 8 Y 3 Y 3 H 6 Y Y 1 Y
    2 Y 1 Y

/-- Configuration 523 (Gonthier's `cf523`): ring size 12. -/
def cf523 : Config := config% 34 H 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y 7 H 1 Y 6 H 1 H 1 Y H 6 Y 2 Y Y 3
    Y Y

/-- Configuration 524 (Gonthier's `cf524`): ring size 13. -/
def cf524 : Config := config% 3 36 H 3 H 11 H 1 Y 3 H 11 Y 4 H 9 H 1 Y 4 H 8 H 1 Y 2 H 8 Y Y 2 Y 1
    Y 2 Y 1 Y 2 Y

/-- Configuration 525 (Gonthier's `cf525`): ring size 13. -/
def cf525 : Config := config% 35 H 2 H 12 Y 3 H 11 Y 3 H 2 H 10 Y 5 H 7 H 1 H 1 Y 7 Y 1 Y 6 H 6 Y 2
    Y Y 3 Y Y

/-- Configuration 526 (Gonthier's `cf526`): ring size 13. -/
def cf526 : Config := config% 34 H 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 5 H 1 H 1 H 2 H 9 Y 6 Y 1 Y Y Y 4
    Y Y Y

/-- Configuration 527 (Gonthier's `cf527`): ring size 13. -/
def cf527 : Config := config% 27 H 2 H 12 Y 4 H 2 H 11 Y 5 H 8 H 1 H 1 Y 2 Y 6 Y 1 Y 1 Y 4 H 5 Y 2
    H 4 Y Y 1 Y

/-- Configuration 528 (Gonthier's `cf528`): ring size 12. -/
def cf528 : Config := config% 31 H 10 H 1 Y 3 H 10 Y 4 H 2 H 9 Y 2 H 1 Y 5 H 7 H 7 Y 1 H 1 Y 2 Y Y
    Y 2 Y

/-- Configuration 529 (Gonthier's `cf529`): ring size 13, symmetric. -/
def cf529 : Config := config% * 35 H 2 H 12 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 5 H 9 H 9 H 9 Y 4 Y Y 1 Y 1
    Y 1 Y 2 Y 1 Y

/-- Configuration 530 (Gonthier's `cf530`): ring size 13. -/
def cf530 : Config := config% 35 H 11 H 1 Y 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y 7 H 1 Y 7 H 1 Y H 6 Y 2 Y
    Y 3 Y Y

/-- Configuration 531 (Gonthier's `cf531`): ring size 14. -/
def cf531 : Config := config% 34 H 3 H 13 H 13 Y 11 H 1 Y 10 H 1 Y 8 H 9 H 1 Y 9 Y 7 Y 6 H 1 Y 6 H
    1 Y 4 Y Y 1 Y 1 Y

/-- Configuration 532 (Gonthier's `cf532`): ring size 14. -/
def cf532 : Config := config% 37 H 12 H 1 Y 10 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 6 H 1 H 1 H 1 Y 6 Y 1 Y
    Y Y 4 Y Y Y

/-- Configuration 533 (Gonthier's `cf533`): ring size 14. -/
def cf533 : Config := config% 12 33 37 H 2 H 13 Y 3 H 12 Y 4 H 10 H 1 Y 3 H 10 Y 2 H 1 H 1 H 1 Y 6
    Y 1 Y 1 Y 3 Y Y 1 Y 1 Y

/-- Configuration 534 (Gonthier's `cf534`): ring size 14. -/
def cf534 : Config := config% 13 20 30 H 4 H 13 H 13 H 13 Y 11 H 1 Y 10 H 1 Y 9 H 9 H 1 Y 9 Y 6 Y 1
    Y 5 H 1 Y 4 Y Y 1 Y 1 Y

/-- Configuration 535 (Gonthier's `cf535`): ring size 14. -/
def cf535 : Config := config% 7 H 3 H 13 H 13 Y 9 H 3 H 12 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 9 Y 7 Y Y Y
    3 Y 1 Y 2 Y Y

/-- Configuration 536 (Gonthier's `cf536`): ring size 14. -/
def cf536 : Config := config% 35 H 11 H 2 H 13 Y 10 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 8 H 8 Y Y Y
    Y 2 Y 2 Y 1 Y

/-- Configuration 537 (Gonthier's `cf537`): ring size 13. -/
def cf537 : Config := config% 6 H 2 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 6 H 3 H 9 H 9 Y 8 Y 6 Y Y 3 Y 2 H
    4 Y 2 Y Y

/-- Configuration 538 (Gonthier's `cf538`): ring size 13. -/
def cf538 : Config := config% 33 H 2 H 12 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 3 H 9 Y 3 H 8 Y 3 Y 1 Y 2 Y 3
    H 4 Y Y 1 Y

/-- Configuration 539 (Gonthier's `cf539`): ring size 13. -/
def cf539 : Config := config% 6 H 11 H 1 Y 3 H 11 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 2 H 1 Y 3 Y 1 Y 2 Y 2 H
    1 Y 3 Y 1 Y

/-- Configuration 540 (Gonthier's `cf540`): ring size 13. -/
def cf540 : Config := config% 35 H 10 H 1 H 1 Y 3 H 11 Y 3 H 10 Y 5 H 7 H 1 H 1 Y 2 Y 3 Y 3 H 1 Y 4
    Y 1 Y 1 Y 2 Y

/-- Configuration 541 (Gonthier's `cf541`): ring size 14. -/
def cf541 : Config := config% 37 H 12 H 1 Y 10 H 2 H 12 Y 10 H 1 Y 8 H 2 H 10 Y 7 H 2 H 9 Y 7 Y 4 Y
    Y Y 3 Y 1 Y Y

/-- Configuration 542 (Gonthier's `cf542`): ring size 14. -/
def cf542 : Config := config% 34 H 3 H 12 H 1 Y 3 H 12 Y 4 H 10 H 1 Y 3 H 10 Y 4 H 9 H 9 Y 3 Y 2 Y
    Y 1 Y 1 Y 2 Y 1 Y

/-- Configuration 543 (Gonthier's `cf543`): ring size 14. -/
def cf543 : Config := config% 34 H 12 H 1 Y 11 H 1 Y 10 H 10 H 1 Y 9 H 1 Y 7 H 1 H 1 Y 7 Y 6 H 1 Y
    1 Y Y 3 Y Y 2 Y

/-- Configuration 544 (Gonthier's `cf544`): ring size 14. -/
def cf544 : Config := config% 34 H 10 H 1 H 1 H 1 Y 3 H 12 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 2 Y 4 Y Y 1 Y
    1 Y 1 Y 2 Y 1 Y

/-- Configuration 545 (Gonthier's `cf545`): ring size 13. -/
def cf545 : Config := config% 4 5 36 H 4 H 10 H 1 H 1 Y 3 H 11 Y 3 H 10 Y 4 H 8 H 1 Y 2 Y 6 Y 1 Y 4
    H 5 Y Y 1 Y 2 Y

/-- Configuration 546 (Gonthier's `cf546`): ring size 14. -/
def cf546 : Config := config% 36 H 5 H 13 H 13 H 13 H 13 Y 11 H 1 Y 7 H 4 H 11 H 11 H 11 Y 10 Y 6 Y
    1 Y 1 Y 3 Y 1 Y Y 1 Y 1 Y

/-- Configuration 547 (Gonthier's `cf547`): ring size 14. -/
def cf547 : Config := config% 34 H 12 H 1 Y 11 H 11 H 1 Y 8 H 3 H 11 H 11 Y 8 H 2 H 10 Y 7 H 1 Y 7
    Y 1 Y 1 Y 4 Y Y Y 2 Y

/-- Configuration 548 (Gonthier's `cf548`): ring size 14. -/
def cf548 : Config := config% 38 H 2 H 13 Y 6 H 9 H 1 H 1 H 1 Y 3 H 11 Y 5 H 10 H 10 H 10 Y 4 Y Y 1
    Y 1 Y 1 Y 2 Y 1 Y 1 Y

/-- Configuration 549 (Gonthier's `cf549`): ring size 14. -/
def cf549 : Config := config% 33 H 4 H 13 H 13 H 13 Y 11 H 1 Y 10 H 1 Y 7 H 3 H 10 H 10 Y 9 Y 6 Y 1
    Y 3 Y Y 2 H 1 Y 3 Y 1 Y

/-- Configuration 550 (Gonthier's `cf550`): ring size 14. -/
def cf550 : Config := config% 38 H 2 H 13 Y 11 H 1 Y 10 H 1 Y 7 H 9 H 1 Y 9 Y 7 Y 7 H 7 H 7 H 2 H 7
    Y 2 Y Y 3 Y 1 Y 1 Y

/-- Configuration 551 (Gonthier's `cf551`): ring size 13. -/
def cf551 : Config := config% 6 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 6 H 8 Y 6 Y 4 H 1 H 1 H 1 Y H 5
    Y 4 Y 1 Y 1 Y

/-- Configuration 552 (Gonthier's `cf552`): ring size 14. -/
def cf552 : Config := config% 19 20 40 H 2 H 13 Y 3 H 12 Y 4 H 10 H 1 Y 6 H 7 H 1 H 1 H 1 Y 2 Y 8 H
    8 Y 7 Y 1 Y 1 Y 3 Y Y 2 Y

/-- Configuration 553 (Gonthier's `cf553`): ring size 14. -/
def cf553 : Config := config% 36 H 4 H 13 H 13 H 13 Y 11 H 1 Y 6 H 5 H 11 H 11 H 11 H 11 Y 10 Y 6 Y
    1 Y 1 Y 6 H 6 Y 5 Y Y 1 Y 1 Y

/-- Configuration 554 (Gonthier's `cf554`): ring size 14. -/
def cf554 : Config := config% 40 H 12 H 1 Y 11 H 1 Y 10 H 1 Y 9 H 1 Y 5 H 1 H 3 H 9 H 9 Y 2 H 8 Y 7
    H 1 Y 1 Y 2 Y 3 Y Y 1 Y

/-- Configuration 555 (Gonthier's `cf555`): ring size 14. -/
def cf555 : Config := config% 37 H 12 H 1 Y 9 H 3 H 12 H 12 Y 10 H 1 Y 9 H 1 Y 7 H 1 H 1 Y 7 Y 7 H
    7 Y 2 Y Y 3 Y Y 2 Y

/-- Configuration 556 (Gonthier's `cf556`): ring size 12. -/
def cf556 : Config := config% 30 H 10 H 1 Y 7 H 3 H 10 H 10 Y 8 H 1 Y 6 H 2 H 8 Y 6 Y Y Y 4 Y Y Y

/-- Configuration 557 (Gonthier's `cf557`): ring size 12. -/
def cf557 : Config := config% 10 31 H 10 H 1 Y 8 H 9 H 1 Y 8 H 1 Y 7 H 1 Y 5 H 1 Y 6 H 1 Y 5 Y 1 Y
    3 Y Y

/-- Configuration 558 (Gonthier's `cf558`): ring size 13. -/
def cf558 : Config := config% 27 H 11 H 1 Y 8 H 3 H 11 H 11 Y 9 H 1 Y 8 H 1 Y 7 H 1 Y 6 Y Y Y 4 Y Y
    Y

/-- Configuration 559 (Gonthier's `cf559`): ring size 13. -/
def cf559 : Config := config% 32 H 2 H 12 Y 10 H 1 Y 8 H 9 H 1 Y 8 H 1 Y 8 Y 5 H 1 Y 6 H 1 Y 4 Y 1
    Y 1 Y 2 Y

/-- Configuration 560 (Gonthier's `cf560`): ring size 12. -/
def cf560 : Config := config% 23 H 2 H 11 Y 9 H 1 Y 7 H 2 H 9 Y 7 H 1 Y 3 Y Y 3 H 1 H 1 Y H 4 Y Y 1
    Y

/-- Configuration 561 (Gonthier's `cf561`): ring size 12. -/
def cf561 : Config := config% 29 H 10 H 1 Y 8 H 2 H 10 Y 8 H 1 Y 5 H 3 H 8 H 8 Y 6 Y Y 2 H 1 Y 2 Y
    Y Y

/-- Configuration 562 (Gonthier's `cf562`): ring size 14, symmetric. -/
def cf562 : Config := config% * 33 H 2 H 13 Y 11 H 1 Y 10 H 1 Y 9 H 9 H 1 Y 8 H 1 Y 8 Y 6 Y 4 Y 2 H
    1 Y 4 Y 1 Y 2 Y

/-- Configuration 563 (Gonthier's `cf563`): ring size 14. -/
def cf563 : Config := config% 31 H 2 H 13 Y 3 H 2 H 12 Y 3 H 11 Y 3 H 2 H 10 Y 2 Y 7 H 1 Y 6 Y 1 Y
    1 Y 4 H 4 Y Y 1 Y

/-- Configuration 564 (Gonthier's `cf564`): ring size 14. -/
def cf564 : Config := config% 8 9 34 H 12 H 1 Y 11 H 1 Y 10 H 10 H 1 Y 9 H 1 Y 7 H 1 H 1 Y 7 Y 6 H
    7 Y 3 Y Y Y 3 Y Y

/-- Configuration 565 (Gonthier's `cf565`): ring size 13. -/
def cf565 : Config := config% 34 H 2 H 12 Y 8 H 3 H 11 H 11 Y 9 H 1 Y 7 H 2 H 9 Y 8 Y 6 H 7 Y Y 1 Y
    4 H 4 Y Y 1 Y

/-- Configuration 566 (Gonthier's `cf566`): ring size 13. -/
def cf566 : Config := config% 17 H 11 H 1 Y 9 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 8 H 1 Y 6 H 1 H 1 Y H 6 Y
    5 Y Y 1 Y 1 Y

/-- Configuration 567 (Gonthier's `cf567`): ring size 10, symmetric. -/
def cf567 : Config := config% * 6 H 2 H 9 Y 7 H 1 Y 7 H 7 H 7 H 7 H 7 Y 5 Y Y Y Y Y

/-- Configuration 568 (Gonthier's `cf568`): ring size 11, symmetric. -/
def cf568 : Config := config% * 24 H 8 H 2 H 10 Y 8 H 6 H 3 H 9 H 9 Y 8 H 8 Y Y Y Y Y Y Y

/-- Configuration 569 (Gonthier's `cf569`): ring size 11, symmetric. -/
def cf569 : Config := config% * 23 H 6 H 4 H 10 H 10 H 10 Y 7 H 9 H 9 H 9 Y Y Y Y Y 4 H 1 Y 3 Y 1 Y

/-- Configuration 570 (Gonthier's `cf570`): ring size 11. -/
def cf570 : Config := config% 27 H 9 H 1 Y 3 H 9 Y 6 H 5 H 1 H 1 H 1 Y 2 Y 3 Y 1 Y 1 Y 1 Y 2 Y

/-- Configuration 571 (Gonthier's `cf571`): ring size 11. -/
def cf571 : Config := config% 27 H 9 H 1 Y 3 H 9 Y 5 H 6 H 1 H 1 Y 2 H 1 Y 3 Y 1 Y 1 Y 3 Y Y

/-- Configuration 572 (Gonthier's `cf572`): ring size 11. -/
def cf572 : Config := config% 6 H 2 H 10 Y 8 H 1 Y 4 H 8 Y 5 H 1 Y 6 H 1 Y 5 H 1 Y 4 H 1 Y 3 Y 1 Y

/-- Configuration 573 (Gonthier's `cf573`): ring size 12. -/
def cf573 : Config := config% 24 H 7 H 4 H 11 H 11 H 11 Y 8 H 9 H 1 Y 9 H 9 Y Y Y Y Y 4 H 1 Y 3 Y 1
    Y

/-- Configuration 574 (Gonthier's `cf574`): ring size 12. -/
def cf574 : Config := config% 33 H 3 H 10 H 1 Y 7 H 10 H 2 H 10 Y 2 H 9 Y Y 6 H 1 H 1 Y 2 Y 1 Y 2 H
    1 Y 1 Y Y

/-- Configuration 575 (Gonthier's `cf575`): ring size 12. -/
def cf575 : Config := config% 12 13 28 H 2 H 11 Y 9 H 1 Y 6 H 3 H 9 H 9 Y 7 H 1 Y 7 Y 5 Y Y Y 2 Y 2
    Y

/-- Configuration 576 (Gonthier's `cf576`): ring size 12, symmetric. -/
def cf576 : Config := config% * 27 H 10 H 1 Y 3 H 10 Y 3 H 9 Y 5 H 6 H 1 H 1 Y 2 Y 3 Y 1 Y 1 Y 1 Y
    2 Y

/-- Configuration 577 (Gonthier's `cf577`): ring size 12. -/
def cf577 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 4 H 5 H 9 H 9 H 9 H 9 Y 8 Y 6 Y Y Y Y 3 Y 1 Y

/-- Configuration 578 (Gonthier's `cf578`): ring size 12. -/
def cf578 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 6 H 3 H 9 H 9 Y 7 H 8 Y 6 Y Y Y 4 H 4 Y 2 Y Y

/-- Configuration 579 (Gonthier's `cf579`): ring size 12. -/
def cf579 : Config := config% 30 H 2 H 11 Y 4 H 9 H 1 Y 5 H 7 H 1 H 1 Y 3 H 8 Y 3 Y 1 Y 1 Y 1 Y 2 Y
    1 Y

/-- Configuration 580 (Gonthier's `cf580`): ring size 12. -/
def cf580 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 7 H 2 H 9 Y 6 H 8 Y 6 Y Y 5 H 1 Y 4 H 1 Y 3 Y 1
    Y

/-- Configuration 581 (Gonthier's `cf581`): ring size 12, symmetric. -/
def cf581 : Config := config% * 31 H 9 H 1 H 1 Y 4 H 9 H 1 Y 4 H 8 H 1 Y 2 H 1 Y 3 Y 1 Y 1 Y 1 Y 3
    Y Y

/-- Configuration 582 (Gonthier's `cf582`): ring size 12. -/
def cf582 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 5 H 8 Y 6 Y 6 H 1 Y 5 H 1 Y 4 H 1 Y 3 Y
    1 Y

/-- Configuration 583 (Gonthier's `cf583`): ring size 11. -/
def cf583 : Config := config% 6 H 2 H 10 Y 8 H 1 Y 4 H 8 Y 5 H 1 Y 6 H 1 Y 4 H 1 H 1 Y H 4 Y Y 1 Y

/-- Configuration 584 (Gonthier's `cf584`): ring size 13. -/
def cf584 : Config := config% 8 9 33 H 2 H 12 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 2 H 9 Y 2 Y 6 H 1 Y 6 Y 1
    Y 2 Y 3 Y Y

/-- Configuration 585 (Gonthier's `cf585`): ring size 13. -/
def cf585 : Config := config% 30 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 5 H 4 H 9 H 9 H 9 Y 8 Y 6 Y Y Y Y 3 Y
    1 Y

/-- Configuration 586 (Gonthier's `cf586`): ring size 13. -/
def cf586 : Config := config% 30 H 3 H 12 H 12 Y 10 H 1 Y 7 H 3 H 10 H 10 Y 8 H 1 Y 8 Y 6 Y Y Y Y 2
    Y 2 Y

/-- Configuration 587 (Gonthier's `cf587`): ring size 13. -/
def cf587 : Config := config% 27 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 7 H 2 H 9 Y 7 H 8 Y 6 Y Y Y 4 H 4 Y 2
    Y Y

/-- Configuration 588 (Gonthier's `cf588`): ring size 13. -/
def cf588 : Config := config% 24 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 7 H 2 H 9 Y 8 Y 6 Y 6 H 6 Y 2 Y Y
    2 Y 2 Y

/-- Configuration 589 (Gonthier's `cf589`): ring size 13. -/
def cf589 : Config := config% 16 17 31 H 11 H 1 Y 3 H 11 Y 3 H 10 Y 3 H 9 Y 3 H 1 H 1 Y 3 Y 3 H 1 Y
    4 Y 1 Y 1 Y 2 Y

/-- Configuration 590 (Gonthier's `cf590`): ring size 13. -/
def cf590 : Config := config% 7 H 3 H 12 H 12 Y 7 H 4 H 11 H 11 H 11 Y 8 H 2 H 10 Y 9 Y 7 Y Y Y Y 3
    Y 2 Y Y

/-- Configuration 591 (Gonthier's `cf591`): ring size 12. -/
def cf591 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 7 H 2 H 9 Y 8 H 8 H 8 H 8 Y 6 Y Y 4 H 5 Y 3 Y Y
    Y

/-- Configuration 592 (Gonthier's `cf592`): ring size 12. -/
def cf592 : Config := config% 6 H 2 H 11 Y 9 H 1 Y 8 H 1 Y 5 H 8 Y 6 Y 6 H 1 Y 4 H 1 H 1 Y H 4 Y Y
    1 Y

/-- Configuration 593 (Gonthier's `cf593`): ring size 13. -/
def cf593 : Config := config% 15 H 11 H 1 Y 10 H 1 Y 8 H 2 H 10 Y 7 H 8 H 1 Y 7 Y 5 H 7 H 7 Y Y 1 Y
    2 Y 2 Y Y

/-- Configuration 594 (Gonthier's `cf594`): ring size 13. -/
def cf594 : Config := config% 6 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 5 H 9 Y 3 H 1 H 1 H 1 Y 1 Y Y Y 4 H 4 Y
    2 Y Y

/-- Configuration 595 (Gonthier's `cf595`): ring size 13. -/
def cf595 : Config := config% 41 H 2 H 12 Y 3 H 2 H 11 Y 4 H 1 H 8 H 1 H 1 Y 3 H 9 H 9 Y 1 H 1 Y 1
    Y Y 1 Y 1 Y 2 Y 1 Y

/-- Configuration 596 (Gonthier's `cf596`): ring size 13. -/
def cf596 : Config := config% 16 17 24 H 2 H 12 Y 10 H 1 Y 9 H 1 Y 8 H 1 Y 6 H 8 Y 6 Y Y 4 H 1 H 1
    Y H 4 Y Y 1 Y

/-- Configuration 597 (Gonthier's `cf597`): ring size 14, symmetric. -/
def cf597 : Config := config% * 19 20 36 H 2 H 13 Y 11 H 1 Y 10 H 1 Y 9 H 9 H 1 Y 8 H 9 Y 5 H 1 Y 1
    Y Y 4 H 5 Y 3 Y Y Y

/-- Configuration 598 (Gonthier's `cf598`): ring size 12. -/
def cf598 : Config := config% 31 H 2 H 11 Y 6 H 7 H 1 H 1 H 1 Y 3 H 9 Y 3 H 8 Y 3 Y 1 Y 1 Y 1 Y 2 Y
    1 Y

/-- Configuration 599 (Gonthier's `cf599`): ring size 12. -/
def cf599 : Config := config% 30 H 10 H 1 Y 3 H 10 Y 5 H 2 H 9 Y 2 Y 4 H 7 Y 2 H 6 Y 2 H 5 Y 2 Y Y
    2 Y

/-- Configuration 600 (Gonthier's `cf600`): ring size 12. -/
def cf600 : Config := config% 31 H 10 H 1 Y 3 H 10 Y 4 H 2 H 9 Y 2 H 1 Y 4 H 7 Y 2 H 6 Y 2 Y Y 3 Y
    Y

/-- Configuration 601 (Gonthier's `cf601`): ring size 13. -/
def cf601 : Config := config% 1 2 26 32 H 2 H 12 Y 10 H 1 Y 6 H 4 H 10 H 10 H 10 Y 8 H 1 Y 8 Y 6 Y
    Y Y 2 Y 2 Y 1 Y

/-- Configuration 602 (Gonthier's `cf602`): ring size 13. -/
def cf602 : Config := config% 31 H 11 H 1 Y 3 H 11 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 2 H 1 Y 3 Y 1 Y 1 Y 4
    Y 3 Y 1 Y

/-- Configuration 603 (Gonthier's `cf603`): ring size 13. -/
def cf603 : Config := config% 31 H 2 H 12 Y 3 H 11 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 3 H 8 Y 3 Y 1 Y 1 Y 1
    Y 2 Y 1 Y

/-- Configuration 604 (Gonthier's `cf604`): ring size 13. -/
def cf604 : Config := config% 31 H 11 H 1 Y 3 H 11 Y 3 H 10 Y 4 H 2 H 9 Y 2 Y 3 Y 2 H 6 Y 2 H 5 Y 2
    Y Y 2 Y

/-- Configuration 605 (Gonthier's `cf605`): ring size 13. -/
def cf605 : Config := config% 6 H 2 H 12 Y 10 H 1 Y 7 H 3 H 10 H 10 Y 7 H 9 Y 7 Y Y Y 4 H 5 Y 2 H 4
    Y 2 Y Y

/-- Configuration 606 (Gonthier's `cf606`): ring size 12. -/
def cf606 : Config := config% 30 H 2 H 11 Y 5 H 8 H 1 H 1 Y 3 H 9 Y 4 H 7 H 1 Y 3 Y 1 Y 1 Y 4 H 4 Y
    Y 1 Y

/-- Configuration 607 (Gonthier's `cf607`): ring size 13. -/
def cf607 : Config := config% 31 H 11 H 1 Y 3 H 11 Y 4 H 2 H 10 Y 3 H 1 Y 4 H 8 Y 2 H 7 Y 2 Y Y 2 H
    1 Y 1 Y Y

/-- Configuration 608 (Gonthier's `cf608`): ring size 13. -/
def cf608 : Config := config% 35 H 2 H 12 Y 5 H 9 H 1 H 1 Y 3 H 2 H 10 Y 3 H 9 Y 3 Y 1 Y 3 H 6 Y Y
    1 Y 2 Y 1 Y

/-- Configuration 609 (Gonthier's `cf609`): ring size 13. -/
def cf609 : Config := config% 27 H 11 H 1 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 9 Y 3 H 1 Y 3 Y 1 Y 4 H 1 Y H
    4 Y Y 1 Y

/-- Configuration 610 (Gonthier's `cf610`): ring size 12. -/
def cf610 : Config := config% 29 H 10 H 1 Y 3 H 10 Y 4 H 8 H 1 Y 2 H 1 H 1 H 1 Y 3 Y 1 Y 5 Y 3 H 1
    Y 1 Y Y

/-- Configuration 611 (Gonthier's `cf611`): ring size 12. -/
def cf611 : Config := config% 23 H 10 H 1 Y 3 H 10 Y 4 H 8 H 1 Y 3 H 8 Y 6 Y 1 Y 3 H 1 H 1 Y H 4 Y
    Y 1 Y

/-- Configuration 612 (Gonthier's `cf612`): ring size 13. -/
def cf612 : Config := config% 23 H 11 H 1 Y 4 H 10 H 1 Y 3 H 10 Y 5 H 1 Y 4 Y Y 2 H 1 H 1 H 1 Y 1 Y
    Y Y Y

/-- Configuration 613 (Gonthier's `cf613`): ring size 14. -/
def cf613 : Config := config% 16 17 32 H 12 H 1 Y 3 H 12 Y 3 H 11 Y 3 H 10 Y 3 H 2 H 9 Y 2 Y 3 Y 3
    H 1 Y 4 Y 1 Y 1 Y 2 Y

/-- Configuration 614 (Gonthier's `cf614`): ring size 14. -/
def cf614 : Config := config% 11 12 33 H 3 H 13 H 13 Y 10 H 2 H 12 Y 8 H 3 H 11 H 11 Y 9 H 1 Y 9 Y
    7 Y Y Y Y 2 Y 2 Y 1 Y

/-- Configuration 615 (Gonthier's `cf615`): ring size 14. -/
def cf615 : Config := config% 12 13 30 36 H 2 H 13 Y 11 H 1 Y 9 H 2 H 11 Y 8 H 2 H 10 Y 8 H 1 Y 5 Y
    Y 3 H 6 Y 3 Y Y Y 2 Y

/-- Configuration 616 (Gonthier's `cf616`): ring size 13. -/
def cf616 : Config := config% 30 H 11 H 1 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 9 Y 2 H 1 H 1 Y 3 Y 1 Y 5 Y 4
    H 1 Y 3 Y 1 Y

/-- Configuration 617 (Gonthier's `cf617`): ring size 13. -/
def cf617 : Config := config% 30 H 2 H 12 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 9 Y 4 H 7 H 1 Y 3 Y 1 Y 1 Y 4
    H 4 Y Y 1 Y

/-- Configuration 618 (Gonthier's `cf618`): ring size 14. -/
def cf618 : Config := config% 35 H 2 H 13 Y 3 H 12 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 4 H 9 H 9 Y 3 Y 1 Y 1
    Y 1 Y 1 Y 2 Y 1 Y

/-- Configuration 619 (Gonthier's `cf619`): ring size 14. -/
def cf619 : Config := config% 35 H 12 H 1 Y 3 H 12 Y 4 H 10 H 1 Y 3 H 2 H 10 Y 2 H 1 Y 3 Y 3 H 7 Y
    Y 1 Y 4 Y 3 Y 1 Y

/-- Configuration 620 (Gonthier's `cf620`): ring size 14, symmetric. -/
def cf620 : Config := config% * 31 H 12 H 1 Y 3 H 12 Y 3 H 11 Y 3 H 10 Y 3 H 2 H 9 Y 2 Y 3 Y 2 H 6
    Y 1 H 1 Y 1 Y Y 2 Y

/-- Configuration 621 (Gonthier's `cf621`): ring size 14. -/
def cf621 : Config := config% 34 H 2 H 13 Y 3 H 12 Y 5 H 9 H 1 H 1 Y 3 H 10 Y 4 H 8 H 1 Y 3 Y 1 Y 1
    Y 1 Y 2 Y 1 Y 1 Y

/-- Configuration 622 (Gonthier's `cf622`): ring size 11, symmetric. -/
def cf622 : Config := config% * 6 H 2 H 10 Y 8 H 1 Y 8 H 8 H 8 H 8 H 8 H 8 Y 6 Y Y Y Y Y Y

/-- Configuration 623 (Gonthier's `cf623`): ring size 12. -/
def cf623 : Config := config% 31 H 10 H 1 Y 3 H 10 Y 7 H 5 H 1 H 1 H 1 H 1 Y 2 Y 3 Y 1 Y 1 Y 1 Y 1
    Y 2 Y

/-- Configuration 624 (Gonthier's `cf624`): ring size 12. -/
def cf624 : Config := config% 31 H 10 H 1 Y 3 H 10 Y 6 H 6 H 1 H 1 H 1 Y 2 H 1 Y 3 Y 1 Y 1 Y 1 Y 3
    Y Y

/-- Configuration 625 (Gonthier's `cf625`): ring size 13. -/
def cf625 : Config := config% 12 13 32 H 2 H 12 Y 10 H 1 Y 6 H 4 H 10 H 10 H 10 Y 8 H 1 Y 8 Y 6 Y Y
    Y Y 2 Y 2 Y

/-- Configuration 626 (Gonthier's `cf626`): ring size 13. -/
def cf626 : Config := config% 31 H 11 H 1 Y 3 H 11 Y 4 H 9 H 1 Y 5 H 7 H 1 H 1 Y 2 Y 3 Y 1 Y 1 Y 1
    Y 1 Y 2 Y

/-- Configuration 627 (Gonthier's `cf627`): ring size 13, symmetric. -/
def cf627 : Config := config% * 30 H 11 H 1 Y 3 H 11 Y 3 H 10 Y 6 H 6 H 1 H 1 H 1 Y 2 Y 3 Y 1 Y 1 Y
    1 Y 1 Y 2 Y

/-- Configuration 628 (Gonthier's `cf628`): ring size 13. -/
def cf628 : Config := config% 6 H 2 H 12 Y 10 H 1 Y 6 H 4 H 10 H 10 H 10 Y 8 H 9 Y 7 Y Y Y Y 4 H 4
    Y 2 Y Y

/-- Configuration 629 (Gonthier's `cf629`): ring size 13. -/
def cf629 : Config := config% 35 H 11 H 1 Y 3 H 11 Y 4 H 9 H 1 Y 3 H 1 H 1 H 1 Y 3 Y 1 Y 2 H 1 Y 5
    Y 1 Y 3 Y Y

/-- Configuration 630 (Gonthier's `cf630`): ring size 14. -/
def cf630 : Config := config% 27 H 2 H 13 Y 11 H 1 Y 9 H 2 H 11 Y 9 H 8 H 2 H 10 Y 9 Y 7 Y Y 6 H 6
    Y 2 Y Y 2 Y 2 Y

/-- Configuration 631 (Gonthier's `cf631`): ring size 13. -/
def cf631 : Config := config% 31 H 11 H 1 Y 3 H 11 Y 6 H 7 H 1 H 1 H 1 Y 3 H 9 Y 5 Y 1 Y 1 Y 1 Y 3
    H 1 Y 3 Y 1 Y

/-- Configuration 632 (Gonthier's `cf632`): ring size 13. -/
def cf632 : Config := config% 35 H 11 H 1 Y 3 H 11 Y 5 H 2 H 10 Y 2 H 1 Y 4 H 8 Y 2 H 7 Y 2 H 6 Y 2
    Y Y 3 Y Y

/-- Configuration 633 (Gonthier's `cf633`): ring size 12, symmetric. -/
def cf633 : Config := config% * 6 H 2 H 11 Y 9 H 1 Y 9 H 9 H 9 H 9 H 9 H 9 H 9 Y 7 Y Y Y Y Y Y Y

/-- The 633 reducible configurations: `theConfigs = [cf001, cf002, ..., cf633]`, so
configuration `n` has index `n - 1`. -/
def theConfigs : List Config := [cf001, cf002, cf003, cf004, cf005, cf006, cf007, cf008, cf009,
  cf010, cf011, cf012, cf013, cf014, cf015, cf016, cf017, cf018, cf019, cf020, cf021, cf022, cf023,
  cf024, cf025, cf026, cf027, cf028, cf029, cf030, cf031, cf032, cf033, cf034, cf035, cf036, cf037,
  cf038, cf039, cf040, cf041, cf042, cf043, cf044, cf045, cf046, cf047, cf048, cf049, cf050, cf051,
  cf052, cf053, cf054, cf055, cf056, cf057, cf058, cf059, cf060, cf061, cf062, cf063, cf064, cf065,
  cf066, cf067, cf068, cf069, cf070, cf071, cf072, cf073, cf074, cf075, cf076, cf077, cf078, cf079,
  cf080, cf081, cf082, cf083, cf084, cf085, cf086, cf087, cf088, cf089, cf090, cf091, cf092, cf093,
  cf094, cf095, cf096, cf097, cf098, cf099, cf100, cf101, cf102, cf103, cf104, cf105, cf106, cf107,
  cf108, cf109, cf110, cf111, cf112, cf113, cf114, cf115, cf116, cf117, cf118, cf119, cf120, cf121,
  cf122, cf123, cf124, cf125, cf126, cf127, cf128, cf129, cf130, cf131, cf132, cf133, cf134, cf135,
  cf136, cf137, cf138, cf139, cf140, cf141, cf142, cf143, cf144, cf145, cf146, cf147, cf148, cf149,
  cf150, cf151, cf152, cf153, cf154, cf155, cf156, cf157, cf158, cf159, cf160, cf161, cf162, cf163,
  cf164, cf165, cf166, cf167, cf168, cf169, cf170, cf171, cf172, cf173, cf174, cf175, cf176, cf177,
  cf178, cf179, cf180, cf181, cf182, cf183, cf184, cf185, cf186, cf187, cf188, cf189, cf190, cf191,
  cf192, cf193, cf194, cf195, cf196, cf197, cf198, cf199, cf200, cf201, cf202, cf203, cf204, cf205,
  cf206, cf207, cf208, cf209, cf210, cf211, cf212, cf213, cf214, cf215, cf216, cf217, cf218, cf219,
  cf220, cf221, cf222, cf223, cf224, cf225, cf226, cf227, cf228, cf229, cf230, cf231, cf232, cf233,
  cf234, cf235, cf236, cf237, cf238, cf239, cf240, cf241, cf242, cf243, cf244, cf245, cf246, cf247,
  cf248, cf249, cf250, cf251, cf252, cf253, cf254, cf255, cf256, cf257, cf258, cf259, cf260, cf261,
  cf262, cf263, cf264, cf265, cf266, cf267, cf268, cf269, cf270, cf271, cf272, cf273, cf274, cf275,
  cf276, cf277, cf278, cf279, cf280, cf281, cf282, cf283, cf284, cf285, cf286, cf287, cf288, cf289,
  cf290, cf291, cf292, cf293, cf294, cf295, cf296, cf297, cf298, cf299, cf300, cf301, cf302, cf303,
  cf304, cf305, cf306, cf307, cf308, cf309, cf310, cf311, cf312, cf313, cf314, cf315, cf316, cf317,
  cf318, cf319, cf320, cf321, cf322, cf323, cf324, cf325, cf326, cf327, cf328, cf329, cf330, cf331,
  cf332, cf333, cf334, cf335, cf336, cf337, cf338, cf339, cf340, cf341, cf342, cf343, cf344, cf345,
  cf346, cf347, cf348, cf349, cf350, cf351, cf352, cf353, cf354, cf355, cf356, cf357, cf358, cf359,
  cf360, cf361, cf362, cf363, cf364, cf365, cf366, cf367, cf368, cf369, cf370, cf371, cf372, cf373,
  cf374, cf375, cf376, cf377, cf378, cf379, cf380, cf381, cf382, cf383, cf384, cf385, cf386, cf387,
  cf388, cf389, cf390, cf391, cf392, cf393, cf394, cf395, cf396, cf397, cf398, cf399, cf400, cf401,
  cf402, cf403, cf404, cf405, cf406, cf407, cf408, cf409, cf410, cf411, cf412, cf413, cf414, cf415,
  cf416, cf417, cf418, cf419, cf420, cf421, cf422, cf423, cf424, cf425, cf426, cf427, cf428, cf429,
  cf430, cf431, cf432, cf433, cf434, cf435, cf436, cf437, cf438, cf439, cf440, cf441, cf442, cf443,
  cf444, cf445, cf446, cf447, cf448, cf449, cf450, cf451, cf452, cf453, cf454, cf455, cf456, cf457,
  cf458, cf459, cf460, cf461, cf462, cf463, cf464, cf465, cf466, cf467, cf468, cf469, cf470, cf471,
  cf472, cf473, cf474, cf475, cf476, cf477, cf478, cf479, cf480, cf481, cf482, cf483, cf484, cf485,
  cf486, cf487, cf488, cf489, cf490, cf491, cf492, cf493, cf494, cf495, cf496, cf497, cf498, cf499,
  cf500, cf501, cf502, cf503, cf504, cf505, cf506, cf507, cf508, cf509, cf510, cf511, cf512, cf513,
  cf514, cf515, cf516, cf517, cf518, cf519, cf520, cf521, cf522, cf523, cf524, cf525, cf526, cf527,
  cf528, cf529, cf530, cf531, cf532, cf533, cf534, cf535, cf536, cf537, cf538, cf539, cf540, cf541,
  cf542, cf543, cf544, cf545, cf546, cf547, cf548, cf549, cf550, cf551, cf552, cf553, cf554, cf555,
  cf556, cf557, cf558, cf559, cf560, cf561, cf562, cf563, cf564, cf565, cf566, cf567, cf568, cf569,
  cf570, cf571, cf572, cf573, cf574, cf575, cf576, cf577, cf578, cf579, cf580, cf581, cf582, cf583,
  cf584, cf585, cf586, cf587, cf588, cf589, cf590, cf591, cf592, cf593, cf594, cf595, cf596, cf597,
  cf598, cf599, cf600, cf601, cf602, cf603, cf604, cf605, cf606, cf607, cf608, cf609, cf610, cf611,
  cf612, cf613, cf614, cf615, cf616, cf617, cf618, cf619, cf620, cf621, cf622, cf623, cf624, cf625,
  cf626, cf627, cf628, cf629, cf630, cf631, cf632, cf633]

/-- There are exactly 633 configurations. -/
theorem theConfigs_length : theConfigs.length = 633 := by decide +kernel

/-- Every construction program is well formed in Gonthier's sense (`config_prog`)
and starts with an `H` step. -/
theorem configProg_of_mem_theConfigs :
    ∀ cf ∈ theConfigs, configProg cf.prog = true ∧ cf.prog.head? = some .h := by
  decide +kernel

/-- The ring size (`cprsize`) of every configuration, in order. -/
theorem theConfigs_ringSizes :
    theConfigs.map (fun cf => cprsize cf.prog) = [6, 7, 8, 8, 8, 9, 9, 8, 10, 10, 10, 9, 10, 10, 11,
      11, 11, 11, 10, 12, 11, 12, 13, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 11, 11,
      11, 11, 11, 11, 10, 10, 11, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12,
      12, 12, 12, 12, 12, 12, 11, 11, 11, 12, 12, 12, 12, 10, 11, 12, 12, 12, 11, 13, 12, 12, 12,
      13, 13, 12, 12, 13, 12, 12, 12, 13, 13, 12, 12, 12, 12, 13, 13, 13, 13, 11, 13, 13, 13, 12,
      14, 10, 10, 10, 11, 11, 11, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 11, 12, 12,
      12, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 12, 12, 12,
      12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 13,
      12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
      11, 14, 13, 13, 13, 14, 13, 13, 13, 13, 13, 14, 13, 14, 14, 14, 13, 14, 13, 14, 14, 14, 14,
      14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 14, 14, 14, 14, 14, 11, 12, 12, 12, 12, 12,
      12, 13, 12, 12, 13, 13, 13, 13, 13, 13, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14,
      13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 13, 14, 14, 14, 14, 14, 14, 14, 14,
      14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
      14, 14, 14, 14, 14, 14, 14, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
      11, 11, 12, 10, 12, 12, 12, 12, 11, 11, 12, 12, 12, 12, 11, 12, 12, 12, 12, 12, 12, 12, 11,
      12, 12, 12, 12, 11, 12, 12, 12, 12, 13, 13, 12, 12, 13, 13, 13, 13, 13, 13, 12, 13, 13, 13,
      12, 12, 12, 12, 12, 12, 12, 14, 13, 13, 13, 14, 14, 13, 14, 11, 11, 11, 11, 12, 12, 12, 12,
      12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 11, 12, 11, 12, 12, 12, 12, 12,
      12, 12, 12, 13, 13, 13, 13, 13, 13, 12, 12, 13, 13, 13, 13, 13, 13, 13, 12, 12, 12, 13, 13,
      13, 13, 13, 13, 13, 13, 12, 12, 13, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
      13, 13, 13, 12, 13, 12, 12, 14, 14, 14, 14, 14, 12, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14,
      14, 14, 14, 14, 14, 14, 12, 14, 14, 14, 13, 14, 13, 13, 14, 14, 13, 14, 13, 13, 13, 12, 13,
      13, 13, 13, 12, 13, 13, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 14, 14, 14, 14, 13, 14, 14,
      14, 14, 14, 13, 14, 14, 14, 14, 12, 12, 13, 13, 12, 12, 14, 14, 14, 13, 13, 10, 11, 11, 11,
      11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 13, 13, 13, 13, 13, 13, 13, 12, 12, 13,
      13, 13, 13, 14, 12, 12, 12, 13, 13, 13, 13, 13, 12, 13, 13, 13, 12, 12, 13, 14, 14, 14, 13,
      13, 14, 14, 14, 14, 11, 12, 12, 13, 13, 13, 13, 13, 14, 13, 13, 12] := by
  decide +kernel

/-- Ring-size histogram: entry `i` counts the configurations of ring size `i`. -/
theorem theConfigs_ringSize_histogram :
    (List.range 15).map (fun i =>
      (theConfigs.map (fun cf => cprsize cf.prog)).count i) =
      [0, 0, 0, 0, 0, 0, 1, 1, 5, 8, 31, 81, 175, 194, 137] := by
  decide +kernel

/-- Every ring has between 6 and 14 faces. -/
theorem ringSize_mem_theConfigs :
    ∀ cf ∈ theConfigs, 6 ≤ cprsize cf.prog ∧ cprsize cf.prog ≤ 14 := by
  decide +kernel

/-- Contract-size histogram: entry `i` counts the configurations whose contract
reference has `i` edges; every contract reference has between 1 and 4 edges. -/
theorem theConfigs_contractSizes_histogram :
    (List.range 5).map (fun i =>
      (theConfigs.map (fun cf => cf.contractRef.length)).count i) =
      [0, 513, 15, 61, 44] := by
  decide +kernel

/-- Kernel-size histogram: entry `i` counts the configurations with `i` inner faces
(`cpksize`, the number of `H` steps). -/
theorem theConfigs_kernelSizes_histogram :
    (List.range 13).map (fun i =>
      (theConfigs.map (fun cf => cpksize cf.prog)).count i) =
      [0, 0, 0, 0, 3, 4, 19, 82, 219, 221, 65, 18, 2] := by
  decide +kernel

/-- Exactly 63 configurations carry the symmetry flag. -/
theorem theConfigs_sym_count : (theConfigs.filter (·.sym)).length = 63 := by
  decide +kernel

end

end MetaMathlibExt.FourColor
