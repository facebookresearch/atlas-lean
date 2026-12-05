# The specified rational chain diagonal is coassociative and counital

The chain diagonal ΔK is coassociative through the chain tensor associator. Its counit C_*(K;Q)→Q[0] evaluates each vertex to 1 and is zero in positive degrees. It is natural in K.

## Proof sketch

Make the common-U lifted-rational choice in the coefficient/function dictionary; the native object and scalar below are Q_U, then transported to Q. Use the actual chain diagonal already computed on each simplex basis. The two iterated maps are the same finite sum over a+b+c=n of front-a, middle-b and back-c faces, through the tensor associator; the native AW coassociativity/naturality equations identify these components. The counit sends each degree-zero vertex basis to 1 and all positive degrees to zero. It is a chain map because the two endpoint values of an edge boundary cancel. In (epsilon⊗id)Delta only the (0,n) summand survives, giving the original simplex through the left unitor; in (id⊗epsilon)Delta only (n,0) survives. This is also the public AFMC oplax comultiplication and its public zero-degree counit component. No strong monoidal assertion or private counit declaration credit is used.

## Depends on

- [The actual rational chain diagonal feeding Alexander–Whitney](rational-chain-diagonal-from-native-aw.md)
- [Coassociativity and counitality of the free simplex diagonal](free-simplex-comonoid-laws.md)
- [A common-universe rational cochain dictionary](lifted-rational-function-cochain-dictionary.md)

## Proof depends on

- [Coassociativity of the Alexander–Whitney map](../../../../../../../CategoryTheory/not-yet-classified/alexander-whitney/alexander-whitney-coassoc.md)
- [Alexander Whitney naturality](../../../../../../../CategoryTheory/not-yet-classified/alexander-whitney/alexander-whitney-naturality.md)
- [Alternating Face Map Complex δ](../../../../../../../CategoryTheory/not-yet-classified/alexander-whitney/alternating-face-map-complex.md)
- [Alternating Face Map Complex η f zero](../../../../../../../CategoryTheory/not-yet-classified/alexander-whitney/alternating-face-map-complex-f-zero.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983) — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Definition14.1 and Theorem14.6 pp178–182; the actual coefficient/cochain objects of Theorem14.18 pp185–186.
