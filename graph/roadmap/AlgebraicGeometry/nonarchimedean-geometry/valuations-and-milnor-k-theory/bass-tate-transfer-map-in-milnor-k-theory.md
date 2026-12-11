# Bass–Tate–Kato norm (transfer) map in Milnor $K$-theory

Every finite field extension $E/F$ admits a canonical norm homomorphism $N_{E/F} : K_n^M(E) \to K_n^M(F)$ satisfying Weil reciprocity on $\mathbb{P}_F^1$, the projection formula, and $N_{E/F} \circ i_{E/F} = [E:F]$.

Let $E/F$ be a finite extension of fields and let $i_{E/F} : K_*^M(F) \to K_*^M(E)$ be the natural restriction homomorphism.

**Theorem (Bass–Tate; Kato).** There exists a unique family of group homomorphisms $N_{E/F} : K_n^M(E) \to K_n^M(F)$ ($n \ge 0$) such that:

1. (**Low degrees.**) $N_{E/F} : K_0^M(E) \to K_0^M(F)$ is multiplication by $[E:F]$ on $\mathbb{Z}$, and $N_{E/F} : K_1^M(E) \to K_1^M(F)$ is the ordinary field norm $N_{E/F} : E^\times \to F^\times$.
2. (**Weil reciprocity on $\mathbb{P}_F^1$.**) For every $\alpha \in K_{n+1}^M(F(t))$, summing over all places $v$ of $F(t)/F$ (the monic irreducibles $\pi \in F[t]$ together with $v_\infty$),

$$\sum_{v} N_{\kappa(v)/F}\bigl(\partial_v(\alpha)\bigr) = 0 \qquad \text{in } K_n^M(F).$$

3. (**Functoriality and projection formula.**) $N_{L/F} = N_{E/F} \circ N_{L/E}$ for a tower $F \subseteq E \subseteq L$ of finite extensions, $N_{E/F}(i_{E/F}(\alpha) \cdot \beta) = \alpha \cdot N_{E/F}(\beta)$ for $\alpha \in K_m^M(F)$ and $\beta \in K_n^M(E)$, and $N_{E/F} \circ i_{E/F} = [E:F] \cdot \operatorname{id}$.

## Depends on

- [Milnor $K$-groups of a field](milnor-k-groups-of-a-field.md)
- [Milnor residue homomorphism and tame symbol for discrete valuations](tame-symbol-and-milnor-residue-homomorphism.md)

## Proof depends on

- [Milnor's exact sequence for $K_n^M(F(t))$](milnor-exact-sequence-for-rational-function-fields.md)

## Sources

- Hyman Bass and John Tate, *The Milnor ring of a global field*, in *Algebraic $K$-Theory II*, Lecture Notes in Mathematics 342, Springer, 1973, pp. 349–446 ([doi:10.1007/BFb0073733](https://doi.org/10.1007/BFb0073733)), Chapter I, Section 5, Theorem 5.6, pp. 383–390.
- Philippe Gille and Tamás Szamuely, *Central Simple Algebras and Galois Cohomology*, 2nd ed., Cambridge Studies in Advanced Mathematics 165, Cambridge University Press, 2017 ([doi:10.1017/9781316661277](https://doi.org/10.1017/9781316661277)), Section 7.3, pp. 221–228.
