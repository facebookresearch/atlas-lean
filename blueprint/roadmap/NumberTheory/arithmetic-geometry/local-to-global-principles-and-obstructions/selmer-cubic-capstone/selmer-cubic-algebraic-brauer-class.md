# Algebraic Brauer group of Selmer's cubic

For Selmer's cubic $C \colon 3x^3 + 4y^3 + 5z^3 = 0$ with Jacobian $E$, the locally constant algebraic Brauer quotient $\text{Б}(C)$ is isomorphic to $\text{Ш}(E/\mathbb{Q})/\langle [C] \rangle$ and contains a nontrivial class $\mathcal{A}_\eta$ attached to $\eta \in \text{Ш}(E/\mathbb{Q})$ with $\langle [C], \eta \rangle_{\mathrm{CT}} \ne 0$.

**Theorem (Locally constant algebraic Brauer class on Selmer's cubic).** Let $C \colon 3x^3 + 4y^3 + 5z^3 = 0$ over $\mathbb{Q}$ and let $E = \operatorname{Jac}(C) \colon X^3 + Y^3 + 60 Z^3 = 0$. Then:

1. (**Exact sequence for $\operatorname{Br}_1(C)/\operatorname{Br}_0(C)$**) Because $C(\mathbb{A}_{\mathbb{Q}}) \ne \emptyset$ and $C(\mathbb{Q}) = \emptyset$, the torsor class $[C]$ has exact order $3$ in $\text{Ш}(E/\mathbb{Q})[3]$, and the Hochschild–Serre spectral sequence applied to $0 \to E(\overline{\mathbb{Q}}) \to \operatorname{Pic}(\overline{C}) \xrightarrow{\deg} \mathbb{Z} \to 0$ yields a canonical short exact sequence

$$
0 \longrightarrow \mathbb{Z}/3\mathbb{Z} \xrightarrow{\;1 \mapsto [C]\;} H^1(\mathbb{Q}, E) \xrightarrow{\;\pi\;} \frac{\operatorname{Br}_1(C)}{\operatorname{Br}_0(C)} \longrightarrow 0,
$$

restricting to an isomorphism

$$
\frac{\text{Ш}(E/\mathbb{Q})}{\langle [C] \rangle} \xrightarrow{\;\sim\;} \text{Б}(C) := \ker\!\left(\frac{\operatorname{Br}_1(C)}{\operatorname{Br}_0(C)} \longrightarrow \prod_{v} \frac{\operatorname{Br}_1(C_{\mathbb{Q}_v})}{\operatorname{Br}_0(C_{\mathbb{Q}_v})}\right).
$$

2. (**Existence of an obstructing Brauer class**) Since $E$ has complex multiplication by $\mathbb{Z}[\omega]$ and satisfies $L(E, 1) \ne 0$ (Stephens 1968, $D = 60$), Rubin's theorem (1987) implies that $\text{Ш}(E/\mathbb{Q})$ is finite (so $\text{Ш}(E/\mathbb{Q})_{\mathrm{div}} = 0$). By nondegeneracy of the alternating Cassels–Tate pairing on the finite group $\text{Ш}(E/\mathbb{Q})$, there exists $\eta \in \text{Ш}(E/\mathbb{Q})$ such that $\langle [C], \eta \rangle_{\mathrm{CT}} \ne 0$ in $\mathbb{Q}/\mathbb{Z}$; since $3[C] = 0$, bilinearity forces $\langle [C], \eta \rangle_{\mathrm{CT}} \in \{1/3, 2/3\}$, and its image $\mathcal{A}_\eta := \pi(\eta) \in \text{Б}(C) \subseteq \operatorname{Br}_1(C)/\operatorname{Br}_0(C)$ is a nontrivial algebraic Brauer class on $C$.

## Proof sketch

Because $C(\mathbb{A}_{\mathbb{Q}}) \ne \emptyset$, $\operatorname{Br}(\mathbb{Q}) \hookrightarrow \operatorname{Br}_1(C)$ is injective and $\operatorname{Br}_1(C)/\operatorname{Br}_0(C) \cong H^1(\mathbb{Q}, \operatorname{Pic}(\overline{C}))$. Taking $G_{\mathbb{Q}}$-cohomology of $0 \to E(\overline{\mathbb{Q}}) \to \operatorname{Pic}(\overline{C}) \xrightarrow{\deg} \mathbb{Z} \to 0$ (where the degree map on $\operatorname{Pic}(\overline{C})^{G_{\mathbb{Q}}}$ has image $3\mathbb{Z}$ because $C$ has index $3$ over $\mathbb{Q}$, since $C(\mathbb{Q}) = \emptyset$ and the hyperplane section has degree $3$, and $H^1(\mathbb{Q}, \mathbb{Z}) = 0$) gives $0 \to \mathbb{Z}/3\mathbb{Z} \to H^1(\mathbb{Q}, E) \to \operatorname{Br}_1(C)/\operatorname{Br}_0(C) \to 0$, identifying $\text{Б}(C) \cong \text{Ш}(E/\mathbb{Q})/\langle [C] \rangle$. By Stephens (1968, $D = 60$), $L(E, 1) \ne 0$, so finiteness of $\text{Ш}(E/\mathbb{Q})$ by Rubin (1987) together with nondegeneracy of the Cassels–Tate pairing on $\text{Ш}(E/\mathbb{Q})/\text{Ш}(E/\mathbb{Q})_{\mathrm{div}}$ produces $\eta \in \text{Ш}(E/\mathbb{Q})$ with $\langle [C], \eta \rangle_{\mathrm{CT}} \ne 0$; since $3 \langle [C], \eta \rangle_{\mathrm{CT}} = \langle 3[C], \eta \rangle_{\mathrm{CT}} = 0$, the value lies in $\{1/3, 2/3\}$, and $\eta \notin \langle [C] \rangle$ by alternation so $\mathcal{A}_\eta = \pi(\eta) \ne 0$.

## Depends on

- [Smoothness and Jacobian of Selmer's cubic](selmer-cubic-smoothness-and-genus-one.md)
- [Absence of rational points on Selmer's cubic](selmer-cubic-no-rational-points.md)
- [Hochschild–Serre algebraic Brauer isomorphism](../hasse-principle-and-brauer-groups/hochschild-serre-algebraic-brauer-isomorphism.md)
- [Brauer–Manin obstruction for genus-one curves and the Cassels–Tate pairing](../brauer-manin-obstruction/brauer-manin-for-genus-one-curves-and-sha.md)

## Proof depends on

- [Absence of rational points on Selmer's cubic](selmer-cubic-no-rational-points.md)
- [Hochschild–Serre algebraic Brauer isomorphism](../hasse-principle-and-brauer-groups/hochschild-serre-algebraic-brauer-isomorphism.md)
- [Brauer–Manin obstruction for genus-one curves and the Cassels–Tate pairing](../brauer-manin-obstruction/brauer-manin-for-genus-one-curves-and-sha.md)

## Sources

- Yuri I. Manin, *Le groupe de Brauer–Grothendieck en géométrie diophantienne*, Actes ICM Nice 1970, Vol. 1, Gauthier-Villars, 1971, 401–411, <https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1970.1/ICM1970.1.ocr.pdf>.
- Alexei N. Skorobogatov, *Torsors and Rational Points*, Cambridge Tracts in Mathematics 144, Cambridge University Press, 2001, §6.2, <https://doi.org/10.1017/CBO9780511549588>.
- Karl Rubin, *Tate–Shafarevich groups and $L$-functions of elliptic curves with complex multiplication*, Inventiones Mathematicae 89 (1987), no. 3, 527–559, Theorem A, <https://doi.org/10.1007/BF01388984>.
- Nelson M. Stephens, *The Diophantine equation $X^3 + Y^3 = D Z^3$ and the conjectures of Birch and Swinnerton-Dyer*, Journal für die reine und angewandte Mathematik 231 (1968), 121–162, <https://doi.org/10.1515/crll.1968.231.121>.
