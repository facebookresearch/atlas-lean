/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.BDeuPurity

/-!
# Purity maximizes the BDeu local score

For a discrete variable with `r` states and a parent set with `q` joint
instantiations, the Bayesian Dirichlet equivalent uniform (BDeu) local score
with prior equivalent sample size `α > 0` is maximized over count arrays with
fixed row sums exactly when every row is pure, that is each joint parent
instantiation is observed with a single state. In a SNP pattern, where the
variable is disease status and the parents are SNPs, purity means every joint
genotype is observed only in cases or only in controls.

This module re-exports the proved statement, and the definitions that moved
with it, from `Domains.Biology.StatisticalGenetics.BDeuPurity`, along with its other import
`Batteries.Util.ProofWanted`.

Sources: X. Jiang and R. E. Neapolitan, "Mining pure, strict epistatic
interactions from high-dimensional datasets: ameliorating the curse of
dimensionality", PLoS ONE 7 (2012), e46771,
`https://doi.org/10.1371/journal.pone.0046771`, Eq. (2) and Theorem 1,
a result of A. P. Singh and A. W. Moore (2005).
-/
