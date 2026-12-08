# Satisfaction of the pointer operations

An assignment `σ` of sets of cells to cells
satisfies the operations of `P` when every operation of `P` holds: $\mathrm{alloc}\ x\ i\ p$ gives
$i \in \sigma\,x$; $\mathrm{addr}\ x_1\ x_2$ gives $x_2 \in \sigma\,x_1$; $\mathrm{copy}\ x_1\ x_2$
gives $\sigma\,x_2 \subseteq \sigma\,x_1$; $\mathrm{load}\ x_1\ x_2$ gives
$\sigma\,c \subseteq \sigma\,x_1$ for every cell $c \in \sigma\,x_2$; $\mathrm{store}\ x_1\ x_2$
gives $\sigma\,x_2 \subseteq \sigma\,c$ for every cell $c \in \sigma\,x_1$; and $\mathrm{null}\ x$
imposes nothing. A variable `x` and a site `i` stand here for their cells $\mathrm{inl}\ x$ and
$\mathrm{inr}\ i$.
