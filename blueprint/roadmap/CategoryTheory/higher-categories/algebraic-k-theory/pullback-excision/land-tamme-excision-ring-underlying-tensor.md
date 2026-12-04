# The excision ring has the specified derived-tensor underlying module

The underlying spectrum of A_prime odot_A^(B_prime) B is A_prime tensor_A B. Its B-bimodule fits in I tensor_A B->B->A_prime odot_A^(B_prime) B, with I=fiber(B->B_prime); its map to B_prime is the canonical tensor-induced map.

## Proof sketch

The quotient localization on the Ind lax-pullback category is cofib(i s->identity). Evaluate it on (0,B,0) and map from the same generator. The resulting mapping cofiber is I tensor_A B->B->End_Q(b). Tensoring the A-right-module triangle I->A->A_prime with B gives the identical cofiber. The looped first-generator mapping diagram fixes the A_prime action and shows that the map to B_prime is the canonical one.

## Depends on

- [The Land--Tamme excision ring](land-tamme-excision-ring.md)

## Proof depends on

- [Perfect modules embed in the pullback lax category](perfect-pullback-module-embedding.md)

## Sources

- M.Land and G.Tamme, On the K-theory of pullbacks, Annals of Mathematics190 (2019),877--930 — [source edition](https://doi.org/10.4007/annals.2019.190.3.4), Lemma1.12, Propositions1.13--1.15 and their full bimodule/mapping-diagram proofs, pp11--14.
