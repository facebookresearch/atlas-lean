# Weak pseudorandom function

For every $n$ let $K_n$, $X_n$, $Y_n$ and $S_n$ be finite
nonempty sets and let $F_n : K_n \to X_n \to Y_n$ be a keyed function. An adversary family $D$
gives for every $n$ an adversary $D_n$ with coins in $S_n$: an oracle algorithm whose oracle calls
carry no input, so that it never chooses the inputs, each call being answered by a pair in
$X_n \times Y_n$, and which outputs a bit. Then $F$ is a weak PRF relative to a class of admissible
adversary families when every admissible family $D$ has negligible weak PRF advantage
$\varepsilon(n) = |p_n - r_n|$, that is, for every $c$,
$\varepsilon(n) \le 1/n^c$ for all large $n$. Here $p_n$ is the probability that $D_n$ outputs $1$
when its coins and a key $k \in K_n$ are uniform and each call returns $(x, F_n(k, x))$ for a fresh
uniform $x \in X_n$, and $r_n$ is the probability that $D_n$ outputs $1$ when its coins and a
function $f : X_n \to Y_n$ are uniform and each call returns $(x, f(x))$ for a fresh uniform
$x \in X_n$.

The index $n$ is the security parameter. Boneh and Shoup's Definition 4.3 quantifies over the
efficient adversaries; there is no model of efficient algorithms here, so the class is a parameter,
and the condition holds vacuously when no family is admissible. No condition is imposed on how $F$
is computed.

## Remarks

The source's claims beyond the statement above. Boneh and Shoup define weakly secure PRFs over finite key, input and output spaces, for all efficient adversaries, and call weak security a weaker property than PRF security (version 0.6, Section 4.4.1, Definitions 4.2 and 4.3, pp. 132–133). Their exercises separate the two notions. For a PRF $F$ with outputs in $\{0,1\}^n$ and a super-polynomial input set, they set $F_5((k_1, k_2), (x_1, x_2)) = F(k_1, x_1) \oplus F(k_2, x_2)$; Exercise 4.1(e) asks to show that $F_5$ is not a secure PRF when the keys and inputs of $F$ are also $n$-bit strings and $F$ is a secure PRF, and Exercise 4.2(a) asks to show that $F_5$ is weakly secure when $F$ is weakly secure (Section 4.10, p. 167). The source is a draft textbook, and no settling source is cited for this separation.

Other pages state these related results: [Every PRF is a weak PRF](weak-prfsecure-of-prf-secure.md), and [If PRFs exist, some weak PRF is not a PRF](exists-weak-prfsecure-and-not-prf-secure.md), a separation by a different construction.

## Sources

- M. Naor and O. Reingold, "Number-Theoretic Constructions of Efficient Pseudo-Random Functions", Journal of the ACM 51(2), 2004 (not read; unverified).
- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Section 4.4.1 (Definitions 4.2 and 4.3, pp. 132–133) and Section 4.10 (Exercises 4.1(e) and 4.2(a), p. 167).
