# Reflexivity of a complex Banach space and its realification

A complex Banach space is reflexive if and only if its underlying real Banach space is reflexive.

## Proof outline

James norm-attainment characterizes reflexivity of the common closed unit ball. Every bounded real functional is the real part of a complex functional with the same norm, and attaining the modulus on the balanced unit ball attains the corresponding real maximum after a unit rotation. Conversely real norm attainment supplies complex modulus attainment.

## Depends on

- [Continuous dual of a topological module](../../../../../../../Topology/topological-modules/dual-space.md)

## Proof depends on

- [Real continuous functionals extend to scalar-linear functionals](../../../../../duality-and-weak-topologies/james-compactness-support/duality/real-dual-extension.md)
- [James' reflexivity theorem](../../../../../duality-and-weak-topologies/james-compactness-support/james-reflexivity-theorem/james-reflexivity.md)

## Sources

- Warren B. Moors, A Gentle Introduction to James’ Weak Compactness Theorem and Beyond, Methods of Functional Analysis and Topology 25 (2019), no. 1, 35–83. [Source edition](https://mfat.imath.kiev.ua/article/2019/01/mfat_2019_01_1142.pdf). Theorem 3.16 for real norm attainment; explicit deduction with the norm-preserving real-dual extension.
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; [source module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/RCLike/Extend.lean). StrongDual.extendRCLikeₗᵢ; complete norm-preserving real-linear equivalence read.
