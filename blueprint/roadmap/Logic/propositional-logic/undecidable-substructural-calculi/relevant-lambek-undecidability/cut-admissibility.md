# Cut is admissible for Buszkowski rule extensions

**Theorem (Kanovich, Kuznetsov and Scedrov).** Let $\mathcal R$ be a finite set of [Buszkowski rules](buszkowski-rule-extensions.md). If $\Pi \to A$ and $\Delta_1,A,\Delta_2 \to C$ are derivable in $\mathbf{L}^*+\mathcal R$, then so is $\Delta_1,\Pi,\Delta_2 \to C$. The context sequences $\Pi,\Delta_1,\Delta_2$ may be empty.

## Proof sketch

Induct on the complexity of the cut formula and then on the sum of the depths of the two premise derivations. Commute a cut past a rule that does not introduce its cut formula. A cut principal in both premises for a division reduces to cuts on the two immediate subformulas. A cut against identity is unnecessary. The added rules introduce a primitive type only in the succedent, so they cannot both introduce the cut formula in a single cut.

## Depends on

- [Lambek calculi extended by Buszkowski rules](buszkowski-rule-extensions.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", *Formal Grammar 2015/2016*, LNCS 9804, 240–256, 2016, [doi:10.1007/978-3-662-53042-9_14](https://doi.org/10.1007/978-3-662-53042-9_14). Authors' copy [arXiv:1601.06303v4](https://arxiv.org/abs/1601.06303v4), §3, Theorem 2 and its proof, pp. 5–6.
