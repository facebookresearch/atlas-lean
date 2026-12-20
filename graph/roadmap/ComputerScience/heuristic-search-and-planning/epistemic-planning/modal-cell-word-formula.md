# A modal formula for a cell word

Let $H$ mark even worlds, let $a,b$ be the two agents, and let $\operatorname{enc}(\ell)$ be the propositional test for the bits of a cell symbol $\ell$. Write $\langle x\rangle\theta=\neg K_x\neg\theta$: some world accessible to agent $x$ satisfies $\theta$.

Two formulas read a word starting at the two possible parities. For the empty word $\varepsilon$, put $E(\varepsilon)=H$ and $O(\varepsilon)=\neg H$. For a letter $\ell$ and a word $u$, put

$$
\begin{aligned}
E(\ell u)&=H\land\operatorname{enc}(\ell)\land\langle a\rangle O(u),\\
O(\ell u)&=\neg H\land\operatorname{enc}(\ell)\land\langle b\rangle E(u).
\end{aligned}
$$

The word formula is $\operatorname{wenc}(u)=E(u)\lor O(u)$. It contains no common knowledge operator.

## Depends on

- [Epistemic formulas and knowledge](epistemic-planning-problem.md)
- [The cell-symbol code and parity marker](finite-linear-state-encoding.md)

## Proof depends on

None.

## Sources

- S. Lê Cong, S. Pinchinat and F. Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §3.3, p. 4783, the recursion for the two word formulas immediately before Theorem 2.
