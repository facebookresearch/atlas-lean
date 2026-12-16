# Semialgebraic languages of bounded degree

Let $\Sigma = \{a_1, \dots, a_m\}$. The *Parikh image* of a word $w \in \Sigma^*$ is $\Psi(w) = (|w|_{a_1}, \dots, |w|_{a_m}) \in \mathbb{N}^m$, where $|w|_{a_i}$ is the number of occurrences of $a_i$ in $w$.

For $p \in \mathbb{Z}[X_1, \dots, X_m]$ let $S_p = \{x \in \mathbb{N}^m : p(x) > 0\}$ and $L_{p>0} = \{w \in \Sigma^* : p(\Psi(w)) > 0\}$. A set $S \subseteq \mathbb{N}^m$ is *semialgebraic of degree at most $\ell$* if it is a Boolean combination, by finitely many unions, intersections and complements in $\mathbb{N}^m$, of sets $S_p$ with polynomials $p$ of degree at most $\ell$. A language $L \subseteq \Sigma^*$ is *semialgebraic of degree at most $\ell$* if $L = \{w \in \Sigma^* : \Psi(w) \in S\}$ for such a set $S$. The class of these languages, over all finite alphabets, is $\mathsf{SemiAlg}[\le \ell]$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Section 2, printed p. 4 (the Parikh image); Section 3, printed p. 6 (semi-algebraic sets and languages, and $L_{p>0}$); Appendix A.1, printed p. 13 ($\mathsf{SemiAlg}[\le \ell]$).
