# Brauer–Manin obstruction on Selmer's cubic

For Selmer's cubic $C \colon 3x^3 + 4y^3 + 5z^3 = 0$, the nontrivial class $\mathcal{A}_\eta \in \text{Б}(C) \subseteq \operatorname{Br}_1(C)/\operatorname{Br}_0(C)$ evaluates constantly to $\pm 1/3 \not\equiv 0 \pmod{1}$ on every adelic point $(P_v)_v \in C(\mathbb{A}_{\mathbb{Q}})$, proving $C(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}} = \emptyset$ and explaining the failure of the Hasse principle.

**Theorem (Brauer–Manin explanation of Selmer's counterexample).** Let $C \colon 3x^3 + 4y^3 + 5z^3 = 0$ over $\mathbb{Q}$ and let $\mathcal{A}_\eta = \pi(\eta) \in \text{Б}(C) \subseteq \operatorname{Br}_1(C)/\operatorname{Br}_0(C)$ be the nontrivial algebraic Brauer class attached to an element $\eta \in \text{Ш}(E/\mathbb{Q})$ pairing nontrivially with $[C]$ under the Cassels–Tate pairing. Then for every adelic point $(P_v)_v \in C(\mathbb{A}_{\mathbb{Q}})$,

$$
\bigl\langle (P_v)_v,\, \mathcal{A}_\eta \bigr\rangle_{\mathrm{BM}} = \sum_{v} \operatorname{inv}_v\bigl(\mathcal{A}_\eta(P_v)\bigr) = \bigl\langle [C],\, \eta \bigr\rangle_{\mathrm{CT}} \in \left\{\frac{1}{3},\, \frac{2}{3}\right\} \subset \mathbb{Q}/\mathbb{Z}.
$$

In particular, $\langle (P_v)_v, \mathcal{A}_\eta \rangle_{\mathrm{BM}} \ne 0$ for every $(P_v)_v \in C(\mathbb{A}_{\mathbb{Q}})$, so

$$
C(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}} = C(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}_1} = \emptyset \subsetneq C(\mathbb{A}_{\mathbb{Q}}),
$$

which implies $C(\mathbb{Q}) = \emptyset$ by global reciprocity.

## Proof sketch

By Manin's identification of the Brauer–Manin pairing on a torsor $C$ under an elliptic curve $E$ with the Cassels–Tate pairing on $\text{Ш}(E/\mathbb{Q})$, for any lift $\widetilde{\mathcal{A}}_\eta \in \operatorname{Br}_1(C)$ of $\mathcal{A}_\eta \in \text{Б}(C)$, the local evaluation map $P_v \mapsto \operatorname{inv}_v(\widetilde{\mathcal{A}}_\eta(P_v))$ is constant on $C(\mathbb{Q}_v)$ at every place $v$ (and vanishes outside a finite set of places $S$ depending on the lift), and the global sum $\sum_v \operatorname{inv}_v(\widetilde{\mathcal{A}}_\eta(P_v))$ is independent of the lift and equals $\langle [C], \eta \rangle_{\mathrm{CT}}$. Since $\langle [C], \eta \rangle_{\mathrm{CT}} \in \{1/3, 2/3\}$ is nonzero in $\mathbb{Q}/\mathbb{Z}$, no adelic point lies in the orthogonal locus $C(\mathbb{A}_{\mathbb{Q}})^{\{\widetilde{\mathcal{A}}_\eta\}}$, so $C(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}_1} = C(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}} = \emptyset$.

## Depends on

- [Everywhere local solubility of Selmer's cubic](selmer-cubic-local-solubility.md)
- [Algebraic Brauer group of Selmer's cubic](selmer-cubic-algebraic-brauer-class.md)
- [Global reciprocity and the Brauer–Manin inclusion](../brauer-manin-obstruction/manin-reciprocity-inclusion.md)
- [Brauer–Manin obstruction for genus-one curves and the Cassels–Tate pairing](../brauer-manin-obstruction/brauer-manin-for-genus-one-curves-and-sha.md)

## Proof depends on

- [Algebraic Brauer group of Selmer's cubic](selmer-cubic-algebraic-brauer-class.md)
- [Global reciprocity and the Brauer–Manin inclusion](../brauer-manin-obstruction/manin-reciprocity-inclusion.md)
- [Brauer–Manin obstruction for genus-one curves and the Cassels–Tate pairing](../brauer-manin-obstruction/brauer-manin-for-genus-one-curves-and-sha.md)

## Sources

- Yuri I. Manin, *Le groupe de Brauer–Grothendieck en géométrie diophantienne*, Actes ICM Nice 1970, Vol. 1, Gauthier-Villars, 1971, 401–411, <https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1970.1/ICM1970.1.ocr.pdf>.
- Alexei N. Skorobogatov, *Torsors and Rational Points*, Cambridge Tracts in Mathematics 144, Cambridge University Press, 2001, §6.2, <https://doi.org/10.1017/CBO9780511549588>.
- Barry Mazur, *On the passage from local to global in number theory*, Bulletin of the American Mathematical Society 29 (1993), no. 1, 14–50, <https://doi.org/10.1090/S0273-0979-1993-00414-2>.
