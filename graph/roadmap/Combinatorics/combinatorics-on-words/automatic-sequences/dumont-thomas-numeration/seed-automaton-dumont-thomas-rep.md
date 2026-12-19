# Two-sided periodic points are read by their seed automaton

Let $\eta$ be a substitution on an alphabet
$A$, and let $u : \mathbb{Z} \to A$ be a two-sided periodic point of $\eta$ whose least period
is $p$ and whose seed letters $u_{-1}$ and $u_0$ are growing ($|\eta^k(u_{-1})| \to \infty$
and $|\eta^k(u_0)| \to \infty$ as $k \to \infty$). Let $\mathcal{A}_{\eta,s}$ be the automaton
of the seed $s = u_{-1}|u_0$. Then every $n \in \mathbb{Z}$ has a Dumont–Thomas complement
representation $\mathrm{rep}_u(n)$ with respect to $\eta$, $u$ and $p$, and every word $w$ that
is such a representation of $n$ is accepted by $\mathcal{A}_{\eta,s}$ with output $u_n$.

## Remarks

The source's claims beyond the statement above. In the source an alphabet is a finite set (Section 2, p. 5) and the states of
$\mathcal{A}_{\eta,s}$ are the letters of $A$ and one start state (Section 6, p. 17), so
Theorem 6.1 there shows that such a two-sided periodic point is an automatic sequence for the
Dumont–Thomas complement numeration system (Section 1, p. 4).

## Sources

- Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24 (2024), Article A112, Theorem 6.1.
