/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MiddleQuasiIso

/-!
# Middle-map comparison in a short exact sequence of complexes

For a morphism of short exact sequences of homological complexes, quasi-isomorphisms
on the first and third complexes imply a quasi-isomorphism on the middle complex.
The proof uses the native natural homology sequence and four lemmas. At an endpoint
of an arbitrary complex shape, the native monicity or epicity of the homology map
replaces the absent connecting term. No extension of the index set is required.
-/
