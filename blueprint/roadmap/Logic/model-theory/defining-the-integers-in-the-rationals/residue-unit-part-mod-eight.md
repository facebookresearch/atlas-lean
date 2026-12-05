# The residue modulo $8$ of the odd part of a rational number

For $x \in \mathbb{Q}$, write
$x 2^{-v_2(x)} = n / d$ in lowest terms; `residueUnitPartModEight x` is
$\bar n \cdot \bar d^{-1}$ in $\mathbb{Z}/8\mathbb{Z}$. For $x \neq 0$ this is the class of the odd
part $x 2^{-v_2(x)}$ of $x$, and it equals `PadicInt.toZModPow 3 u` for the unit
$u \in \mathbb{Z}_2^\times$ with $x = 2^{v_2(x)} u$ in $\mathbb{Q}_2$
(`Rat.residueUnitPartModEight_eq_toZModPow`); $x = 0$ is sent to $0$ by convention.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Observation 5, p. 5, where $(a, b)_2$ is computed from $a = 2^\alpha u$ and $b = 2^\beta v$ through $u, v$ modulo $8$.
