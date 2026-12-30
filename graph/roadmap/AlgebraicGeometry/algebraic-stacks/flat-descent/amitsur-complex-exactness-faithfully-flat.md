# Exactness of the extended Amitsur complex for faithfully flat ring maps

For every commutative ring $R$, every $R$-algebra $A$ (not necessarily commutative) that is faithfully flat as an $R$-module, and every $R$-module $M$, the extended Amitsur cochain complex $0 \to M \to A \otimes_R M \to A^{\otimes 2} \otimes_R M \to \cdots$ is exact in every degree. The cited result, for a faithfully flat homomorphism of commutative rings $R \to A$, is the special case of commutative $A$.

Let $R$ be a commutative ring and $A$ an $R$-algebra, not necessarily commutative, and let $(A/R)_\bullet$ be the cosimplicial $R$-algebra with $(A/R)_n = A^{\otimes_R (n+1)}$ for $n \ge 0$ and coface maps $\delta_j^n \colon A^{\otimes_R (n+1)} \to A^{\otimes_R (n+2)}$ inserting $1$ in the $j$-th tensor factor ($0 \le j \le n+1$). For any $R$-module $M$, form the extended Amitsur cochain complex

$$0 \longrightarrow M \xrightarrow{\;d^{-1}\;} A \otimes_R M \xrightarrow{\;d^0\;} A^{\otimes_R 2} \otimes_R M \xrightarrow{\;d^1\;} A^{\otimes_R 3} \otimes_R M \longrightarrow \cdots,$$

where $d^{-1}(m) = 1 \otimes m$ and $d^n = \sum_{j=0}^{n+1} (-1)^j (\delta_j^n \otimes \mathrm{id}_M)$ for $n \ge 0$.

**Lemma.** If $A$ is faithfully flat as an $R$-module, then for every $R$-module $M$ the extended Amitsur cochain complex above is exact in every degree $n \ge -1$.

## Sources

- The Stacks Project (commit `a04446e57ec1`), [Lemma 35.3.6 (Tag 023M)](https://stacks.math.columbia.edu/tag/023M), for all degrees, and [Lemma 35.3.5 (Tag 023L)](https://stacks.math.columbia.edu/tag/023L), for the split-map case used in the proof.
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, Lemma 4.22, for the initial exact sequence only.
