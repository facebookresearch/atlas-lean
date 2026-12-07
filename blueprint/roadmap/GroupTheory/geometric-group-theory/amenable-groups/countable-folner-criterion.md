# The countable Følner criterion

A countable group $G$ satisfies the [left Følner condition](is-amenable.md) if and only if it admits a [right Følner sequence](right-folner-sequences.md).

## Proof sketch

Choose an increasing sequence of finite sets $K_n$ whose union is $G$. Apply the left Følner condition with $K_n^{-1}$ and tolerance $1/(n+1)$ to obtain $E_n$, and put $F_n=E_n^{-1}$. Inversion sends $F_ng\triangle F_n$ bijectively to $g^{-1}E_n\triangle E_n$, so the required ratios tend to zero. A finite group may use the constant sequence $G$.

Conversely, given a finite $K\subseteq G$ and $\varepsilon>0$, choose one sufficiently late $F_n$ for all the finitely many elements of $K^{-1}$. Then $E=F_n^{-1}$ satisfies the left Følner condition for $K$.

## Expansion

Statement prerequisites:

- [Amenable group (Følner condition)](is-amenable.md)
- [Right Følner sequences](right-folner-sequences.md)

Proof prerequisites:

None beyond these definitions and the diagonal choice over an enumeration of a countable set.

## Sources

- T. G. Ceccherini-Silberstein, A. Machì and F. Scarabotti, *Amenable groups and cellular automata*, [Annales de l'Institut Fourier 49(2) (1999), 673–685](https://aif.centre-mersenne.org/item/10.5802/aif.1686.pdf), §4, Theorem 2, p. 678: recalls Følner's left finite-set criterion from Greenleaf [Gr], rather than the right-sequence bridge proved above.
- T. Ceccherini-Silberstein and M. Coornaert, *Linear cellular automata: Garden of Eden Theorem, L-surjunctivity and group rings*, [Algebra and Discrete Mathematics, no. 2 (2006), 22–35](https://adm.luguniv.edu.ua/downloads/issues/2006/N2/adm-n2-3.pdf), §1.4, pp. 26–27: defines amenability by a right-invariant mean and states the countable Følner-sequence criterion using left translates $E\Omega_n$ in equation (1.2).
- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.1, Definition 5.1 and equations (5.1)–(5.3) for the right-sequence convention, Example 5.2 for finite groups, and the closing paragraph on p. 18 for the invariant-measure definition of amenability. The inversion argument above relates this right-sequence convention to the left finite-set condition.
