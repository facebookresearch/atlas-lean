# Defining conditions of an inclusion-constraint generator

A constraint generator `generate`,
for finite `Var` and `Site`, defines the inclusion constraints when, for every guard list `cells`:
$\mathrm{alloc}\ x\ i\ p$ gives $[\mathrm{mem}\ i\ x]$ ($i \in x$); $\mathrm{addr}\ x_1\ x_2$ gives
$[\mathrm{mem}\ x_2\ x_1]$ ($x_2 \in x_1$); $\mathrm{copy}\ x_1\ x_2$ gives
$\mathrm{cond}\ c\ x_2\ x_2\ x_1$ ($c \in x_2 \Rightarrow x_2 \subseteq x_1$) for every cell `c`, in
the order of `allCells`, whatever `cells` is; $\mathrm{load}\ x_1\ x_2$ gives
$\mathrm{cond}\ c\ x_2\ c\ x_1$ ($c \in x_2 \Rightarrow c \subseteq x_1$) and
$\mathrm{store}\ x_1\ x_2$ gives $\mathrm{cond}\ c\ x_1\ x_2\ c$
($c \in x_1 \Rightarrow x_2 \subseteq c$) for each `c` of `cells`, in order; $\mathrm{null}\ x$
gives no constraint; and, for every program `P`, with every cell as a guard: an assignment solves
the constraints of `P` exactly when it satisfies the operations of `P` (`SatisfiesOperations`); an
assignment `σ` solves those of $\mathrm{normalizePointerAlloc}\ x\ i\ y$ exactly when
$i \in \sigma\,x$ and $\sigma\,y \subseteq \sigma\,c$ for every $c \in \sigma\,x$;
$\mathrm{pointsTo}\ \mathit{generate}\ P$ is their least solution; the least solution with the
guards $\mathrm{dereferenceCells}\ P$ equals $\mathrm{pointsTo}\ \mathit{generate}\ P$; and every
permutation `Q` of `P` has the same solutions and the same `pointsTo`. A variable `x` and a site `i`
stand here for their cells $\mathrm{inl}\ x$ and $\mathrm{inr}\ i$.
