# Regular semiflows and regular affine processes

Let $D = \mathbb{R}_+^m \times \mathbb{R}^n$, $\mathcal U = \mathbb{C}_-^m \times i\mathbb{R}^n$, and write $u = (v, w) \in \mathcal U$. Let $\mathcal C$ be the set of continuous functions $\varphi : \mathcal U \to \mathbb{C}$ of the form

$$
\varphi(u) = \langle Aw, w\rangle + \langle B, u\rangle - C + \int_{D\setminus\{0\}}(e^{\langle u, \xi\rangle} - 1 - \langle w, \chi_J(\xi)\rangle)\,M(d\xi)
$$

with $A$ an $n \times n$ symmetric positive semidefinite matrix, $B \in D$, $C \ge 0$ and $M$ a
nonnegative Borel measure on $D \setminus \{0\}$ integrating $\langle\chi_I(\xi), \mathbf 1\rangle + \|\chi_J(\xi)\|^2$, with the truncation function $\chi$ of the
[admissible parameters](admissible-parameters-of-an-affine-process.md); and let $\mathcal C(m, n)$ be the set of maps $\psi = (\psi_Y, \psi_Z) : \mathcal U \to \mathcal U$ with every component of $\psi_Y$ in $\mathcal C$ and
$\psi_Z(v, w) = Bw$ for some real $n \times n$ matrix $B$. A family $(\varphi_t, \psi_t)_{t \ge 0}$ with $\varphi_t \in \mathcal C$ and $\psi_t \in \mathcal C(m, n)$ is a *semiflow* if $\varphi_0 = 0$, $\psi_0(u) = u$,
$\varphi_{t+s}(u) = \varphi_t(u) + \varphi_s(\psi_t(u))$ and $\psi_{t+s}(u) = \psi_t(\psi_s(u))$ for all $s, t \ge 0$ and $u \in \mathcal U$, and *regular* if moreover $\varphi_t(u)$ and $\psi_t(u)$ are continuous in $t$ and the
right-hand derivatives $\partial_t^+\varphi_t(u)|_{t=0}$ and $\partial_t^+\psi_t(u)|_{t=0}$ exist for every $u \in \mathcal U$ and are continuous at $u = 0$. Then:

1. for every regular semiflow there is a unique [regular affine process](regular-affine-process.md) on $D$ with exponents $\phi(t, u) = \varphi_t(u)$ and $\psi(t, u) = \psi_t(u)$;
2. conversely, for admissible parameters, the solutions $\Phi$, $\Psi$ of the [generalized Riccati equations](solutions-of-the-generalized-riccati-equations.md), extended to $\mathbb{R}_+ \times \mathcal U$,
   define a regular semiflow by $\varphi_t = \Phi(t, \cdot)$ and $\psi_t = \Psi(t, \cdot)$.

## Depends on

- [Admissible parameters of an affine process](admissible-parameters-of-an-affine-process.md)
- [Regular affine process](regular-affine-process.md)
- [Solutions of the generalized Riccati equations](solutions-of-the-generalized-riccati-equations.md)

## Proof depends on

None among the pages here.

## Proof outline

The source proves item 1 as Proposition 7.4(i) from Lemma 7.1 (a function is in $\mathcal C$ exactly when $e^{\varphi}$ is the transform $\int f_u\,d\mu$ of an infinitely divisible
substochastic measure $\mu$ on $D$, with a unique representation) and Proposition 7.2(i)–(iii) (the analogous kernels for $\mathcal C(m, n)$ and closure under composition),
with the Chapman–Kolmogorov equation from the semiflow identities; and item 2 as Proposition 7.4(ii), from Proposition 7.2(iv)–(v) (closure of $\mathcal C$ and $\mathcal C(m, n)$
under pointwise limits on the interior) applied to approximations of the Riccati solutions (Lemma 7.5). A proof must establish Lemma 7.1, Proposition 7.2 and
Lemma 7.5 as pages of their own; Lemma 7.1 rests on the Lévy–Khintchine representation of infinitely divisible distributions and an extension from $i\mathbb{R}^d$ to $\mathcal U$.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 7, (7.1), the definition of $\mathcal C(m, n)$, Definition 7.3 and Proposition 7.4. Read in the publisher's open-access copy (Project Euclid).
