# Merel's uniform boundedness theorem for elliptic curve torsion

For every integer $d \ge 1$, there exists a constant $B(d)$ depending only on $d$ such that every elliptic curve $E$ over every number field $K$ of degree $[K : \mathbb{Q}] \le d$ satisfies $|E(K)_{\mathrm{tors}}| \le B(d)$.

**Theorem (Merel, 1996, Théorème — Uniform boundedness of torsion).** For every positive integer $d \ge 1$, there exists an effective constant $B(d) > 0$ depending only on $d$ such that for every number field $K$ with $[K : \mathbb{Q}] \le d$ and every elliptic curve $E$ defined over $K$,

$$
\bigl|E(K)_{\mathrm{tors}}\bigr| \le B(d).
$$

More specifically, for every prime $p$ dividing $|E(K)_{\mathrm{tors}}|$, Merel proved $p \le d^{3 d^2}$ (sharpened to Oesterlé's bound $p \le (3^{d/2} + 1)^2$ for $d \ge 3$, published with proof in Derickx–Kamienny–Stein–Stoll 2023, and extended by Parent 1999 to an explicit uniform bound on prime powers $p^n$ dividing $|E(K)_{\mathrm{tors}}|$).

## Expansion

Merel's proof generalizes Mazur's and Kamienny's formal immersion method from $X_0(p)$ to symmetric powers $X_0(p)^{(d)} \to J_0(p) \to J_{\mathbf{e}}(p)$ using the winding quotient $J_{\mathbf{e}}(p)$. Required sub-nodes include:

- Kamienny's criterion: linear independence of the first $d$ Hecke images $T_1 \mathbf{e}, \dots, T_d \mathbf{e}$ modulo an auxiliary prime $q$ on the winding quotient $J_{\mathbf{e}}(p)$ gives a formal immersion of $X_0(p)^{(d)}_{\mathbb{Z}_q} \to J_{\mathbf{e}}(p)_{\mathbb{Z}_q}$ (Kamienny 1992);
- Kolyvagin–Logachëv / Kato finiteness of $J_{\mathbf{e}}(p)(\mathbb{Q})$ (since $L(f, 1) \ne 0$ for every newform factor of $J_{\mathbf{e}}(p)$);
- Merel's winding-element calculation expressing $\langle T_m \mathbf{e}, \omega \rangle$ via modular symbols and proving linear independence of $T_1 \mathbf{e}, \dots, T_d \mathbf{e}$ for $p > (3^{d/2} + 1)^2$ (Merel 1996, §3; Derickx–Kamienny–Stein–Stoll 2023);
- Parent's (1999) uniform prime-power torsion bound completing the passage from primes $p$ to $|E(K)_{\mathrm{tors}}|$.

## Depends on

- [Modular-curve proof of Mazur's torsion theorem](mazur-torsion-via-modular-curves.md)
- [Mazur's Eisenstein ideal and the Eisenstein quotient](eisenstein-ideal-and-winding-quotient.md)
- [At most $16$ rational torsion points on an elliptic curve over $\mathbb{Q}$](../../mazur-s-torsion-theorem/mazur-torsion-ncard-le.md)

## Proof depends on

- [Modular-curve proof of Mazur's torsion theorem](mazur-torsion-via-modular-curves.md)
- [Mazur's Eisenstein ideal and the Eisenstein quotient](eisenstein-ideal-and-winding-quotient.md)

## Sources

- Loïc Merel, *Bornes pour la torsion des courbes elliptiques sur les corps de nombres*, Inventiones Mathematicae 124 (1996), no. 1–3, 437–449, <https://doi.org/10.1007/s002220050059>.
- Pierre Parent, *Bornes effectives pour la torsion des courbes elliptiques sur les corps de nombres*, Journal für die reine und angewandte Mathematik 506 (1999), 85–116, <https://doi.org/10.1515/crll.1999.009>.
- Maarten Derickx, Sheldon Kamienny, William Stein, and Michael Stoll, *Torsion points on elliptic curves over number fields of small degree*, Algebra & Number Theory 17 (2023), no. 2, 267–308, <https://doi.org/10.2140/ant.2023.17.267>.
