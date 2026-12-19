# Weak pseudorandom function

A keyed family $F_k : \{0,1\}^n \to \{0,1\}^{m}$ is a *weak PRF* if every efficient adversary has negligible advantage in distinguishing an oracle that, on each call, returns a fresh uniform $x \in \{0,1\}^n$ together with $F_k(x)$ (for a uniform key $k$) from one returning $x$ together with $f(x)$ for a uniformly random function $f$. The adversary never chooses the inputs. Every PRF is a weak PRF.

## Depends on

- [PRF advantage](../pseudorandom-functions/prf-advantage.md)

## Remarks

The source's claims beyond the statement above. Boneh and Shoup ask readers to establish a separation of the two notions: if $F$ is a PRF with outputs in $\{0,1\}^\ell$ for some $\ell \ge 1$ and a super-polynomial input set, the family $((k_1, k_2), (x_1, x_2)) \mapsto F(k_1, x_1) \oplus F(k_2, x_2)$ is a weak PRF but not a PRF (version 0.6, Section 4.10, Exercises 4.1(e) and 4.2(a)). The source is a draft textbook, and no settling source is cited for this separation.

## Sources

- M. Naor and O. Reingold, "Number-Theoretic Constructions of Efficient Pseudo-Random Functions", Journal of the ACM 51(2), 2004.
- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Section 4.4.1 (Definitions 4.2 and 4.3) and Section 4.10 (Exercises 4.1(e) and 4.2(a)).
