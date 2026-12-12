# Solution of the master birth, death and innovation model

A function
$f : \mathbb{R} \to \mathbb{N} \to \mathbb{R}$ solves the master BDIM with $N$ classes, birth
rates `lam`, death rates `del` and innovation rate $\nu$ if, at every time $t \ge 0$ and for
every class $1 \le i \le N$, the class size $s \mapsto f(s)(i)$ has derivative
`bdimField N lam del ν (f t) i` within $[0, \infty)$.

## Sources

- introduced here, for the solutions of the master BDIM (2.2) of G. P. Karev et al., BMC Evol. Biol. 2 (2002) 18, which is stated there for class sizes $f_i(t)$ that are functions of continuous time $t$.
