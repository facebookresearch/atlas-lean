# Completed power weights preserve sifted colimits

In the same Honda context, each completed weight T_hat_b=L0 T_b i preserves filtered colimits and reflexive coequalizers formed in the L0-complete category, hence preserves sifted colimits. Complete-category colimits are formed by L0 of the corresponding ordinary module colimit; the inclusion i need not preserve filtered colimits.

## Proof sketch

For a filtered diagram D of complete modules, the completed-category colimit is L0 colim(iD). The L0-equivalence-preservation theorem identifies L0 T_b L0 colim(iD) with L0 T_b colim(iD); ordinary filtered-colimit preservation identifies this with L0 colim(T_b iD), the complete colimit of T_hat_bD after reflecting the units. For reflexive coequalizers, the inclusion preserves the underlying coequalizer because the complete subcategory is full abelian and closed under ordinary cokernels. Ordinary T_b and the left adjoint L0 preserve it. Filtered colimits and reflexive coequalizers generate sifted colimits in this module setting.

## Depends on

- [completed honda power approximation monad](completed-honda-power-approximation-monad.md)

## Proof depends on

- [power approximation preserves l zero equivalences](../completion-continuity-proof/power-approximation-preserves-l-zero-equivalences.md)
- [complete module reflexive coequalizers](../completion-continuity-proof/complete-module-reflexive-coequalizers.md)
- [weight approximation sifted colimits](weight-approximation-sifted-colimits.md)
- [reflector colimit equivalences](../../../../../../CategoryTheory/monads/reflective-monad-descent/reflector-colimit-equivalences.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [publisher edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Corollary 3.22 and proof, pp. 2082–2083; Remark 3.21 warns that finite-free Hom is not filtered-colimit preserving in the complete category.
