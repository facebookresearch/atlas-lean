# Index pair for an isolated invariant set of a flow

An index pair is a compact pair whose difference isolates the invariant set and whose smaller set is the part through which orbits leave; collapsing that exit set to a point produces the space whose homotopy type is the Conley index.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow and let $S$ be an isolated invariant set of $\varphi$, with the notation of [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md); write $\operatorname{cl} Y$ for the closure of $Y \subseteq \mathbb{R}^n$. A pair $(N,L)$ of compact sets with $L \subseteq N \subseteq \mathbb{R}^n$ is an *index pair* for $S$ if

1. $S = \mathrm{Inv}(\operatorname{cl}(N \setminus L),\varphi)$, and $N \setminus L$ is a neighborhood of $S$;
2. $L$ is *positively invariant in* $N$: if $x \in L$, $t \ge 0$ and $\varphi([0,t],x) \subseteq N$, then $\varphi([0,t],x) \subseteq L$; and
3. $L$ is an *exit set* for $N$: if $x \in N$ and $\varphi([0,\infty),x) \not\subseteq N$, then there is $t \ge 0$ with $\varphi([0,t],x) \subseteq N$ and $\varphi(t,x) \in L$.

Condition 3 says that an orbit leaving $N$ in forward time passes through $L$ before it leaves; the exit time $t = 0$ is allowed, so a point of $L$ that leaves $N$ at once satisfies it. This is Salamon's Definition 4.1, and Mischaikow's condition also lets the exit time be $0$. Moeckel's wording of the exit-set condition asks for a time $T > 0$ with $\varphi([0,T),x) \subseteq N$ and $\varphi(T,x) \in L$; taken literally, that wording does not cover points of $L$ that leave $N$ at once, so this page uses Salamon's form. The pair $(\varnothing,\varnothing)$ is an index pair for $S = \varnothing$.

## Depends on

- [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md)

## Proof depends on

None.

## Sources

- D. Salamon, "Connected simple systems and the Conley index of isolated invariant sets", Transactions of the American Mathematical Society 291 (1985), no. 1, 1–41, §4.1, p. 13 (positive invariance in $N$ and Definition 4.1 of an index pair), <https://people.math.ethz.ch/~salamon/PREPRINTS/conleyindex85.pdf>.
- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §5, p. 15 (index pair: the isolation condition, positive invariance of $L$ in $N$, and $L$ as exit set), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §2, p. 236 (positive invariance, exit set, and index pair for an isolated invariant set of a local flow), <https://doi.org/10.1017/S0143385700009445>.
