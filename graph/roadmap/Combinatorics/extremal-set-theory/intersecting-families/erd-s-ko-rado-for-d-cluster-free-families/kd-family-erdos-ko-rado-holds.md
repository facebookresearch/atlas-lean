# Mubayi's Erdős–Ko–Rado conjecture for $K(d)$-families with $3 \le d \le k$, as a statement

For all natural numbers $n$, $k$
and $d$ with $3 \le d \le k$ and $n \ge dk/(d - 1)$, every $K(d)$-family $G$ of $k$-subsets of
$[n] = \{0, 1, \dots, n - 1\}$ satisfies $|G| \le \binom{n-1}{k-1}$, and if
$|G| = \binom{n-1}{k-1}$ then some element of $[n]$ lies in every member of $G$.

Currier writes in his abstract (J. Combin. Theory Ser. A 182 (2021), 105464; text of
arXiv:1812.11153v2): "If $2 \le d \le k$ and $n \ge dk/(d-1)$, a $d$-cluster is defined to be a
collection of $d$ elements of ${[n] \choose k}$ with empty intersection and union of size no more
than $2k$. Mubayi conjectured that the largest size of a $d$-cluster-free family
$\mathcal{F} \subset {[n] \choose k}$ is ${n-1 \choose k-1}$, with equality holding only for a
maximum-sized star. Here, we resolve Mubayi's conjecture and prove a slightly stronger result, thus
completing a new generalization of the Erdős-Ko-Rado Theorem."

As of 7 December 2026, the Lean statement `kdFamilyErdosKoRado_holds` is proved in this library
(Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
The published proof is G. Currier, On the d-cluster generalization of Erdős–Ko–Rado, J. Combin.
Theory Ser. A 182 (2021), 105464, doi 10.1016/j.jcta.2021.105464.

## Sources

- D. Mubayi, in Combinatorics, Probability and Computing, Oberwolfach Reports 3 (2006), no. 48, p. 2922, Conjecture 3, DOI 10.4171/OWR/2006/48; G. Currier, On the d-cluster generalization of Erdős-Ko-Rado, J. Combin. Theory Ser. A 182 (2021), 105464, arXiv:1812.11153v2, abstract and Theorem 2, https://arxiv.org/abs/1812.11153v2.
