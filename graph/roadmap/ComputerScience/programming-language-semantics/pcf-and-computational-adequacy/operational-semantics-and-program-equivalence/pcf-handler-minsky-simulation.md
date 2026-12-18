# The effect-handler encoding returns true exactly on machine halting

Let $n\geq 0$ and $I=\{0,\ldots,n\}$. Consider a deterministic machine with one instruction at each indexed state $q\in I$ and two registers taking values in $\mathbb N=\{0,1,\ldots\}$. It starts at state $0$ with both registers zero. Each instruction either increments register $i\in\{0,1\}$ and jumps to $j\in I$, or tests register $i\in\{0,1\}$ and takes target $j$ if it is zero, taking target $m$ after subtracting one otherwise. For a test, $j,m\in I\cup\{\star\}$, where $\star\notin I$ means halt. In the convention with an explicit halt state, $\star$ is a jump to that state; an indexed halt instruction can be expressed by a test with both targets $\star$.

Choose distinct variables $f_0,\ldots,f_n,x_0,x_1$ and an operation name $\mathit{succ}$. For $t\in I$ put $D_t=f_t\,x_0\,x_1$, and put $D_\star=\mathtt{return}\,()$. The computation $C_q$ for an increment with indices $i,j$ is

$$
\mathtt{let}\ x_i=\lambda y.\,\mathit{succ}\,x_i\ \mathtt{in}\ D_j.
$$

For a test with indices $i,j,m$ it is

$$
\mathtt{with}\ \{\mathtt{return}\ a=D_j,\ \mathit{succ}\,x_i\,k=D_m\}\ \mathtt{handle}\ (x_i\,()).
$$

Here $y,a,k$ are fresh. In the increment, the $x_i$ in the initializer refers to the old register value; in the operation clause of a test, the clause parameter $x_i$ binds the predecessor value in $D_m$. The return clause instead uses the unchanged registers. Set $L_q=\lambda x_0.\,\mathtt{return}\,(\lambda x_1.C_q)$ and $Z=\lambda z.\,\mathtt{return}\,()$ for fresh $z$.

Write $B_S(d)$ for the mutual-recursion abbreviation binding the $f_q$ for $q\in S\subseteq I$ in a value or computation $d$. Eliminating the abbreviation's administrative lets that bind values, it is given by $B_\varnothing(d)=d$ and

$$
B_S(d)=d\bigl[(\mathtt{rec}\,f_q=B_{S\setminus\{q\}}(L_q))/f_q\bigr]_{q\in S}
\qquad(S\ne\varnothing).
$$

The displayed substitution is simultaneous and capture-avoiding. In each substituted value, the newly formed recursive binder binds the free occurrences of $f_q$ in its defining value. Then the encoded program $B_I\bigl((f_0\,Z\,Z);\mathtt{return}\,\mathtt{true}\bigr)$ reduces in finitely many steps to $\mathtt{return}\,\mathtt{true}$ if and only if the machine halts from its initial configuration.

## Depends on

- [Syntax of finitary PCF with effect handlers](finitary-pcf-handler-syntax.md)
- [Small-step reduction for finitary PCF with deep handlers](finitary-pcf-handler-reduction.md)
- [Finite reachability in an operational semantics](operational-semantics-over-labelled-transition-s/steps.md)

## Proof depends on

None.

## Sources

- Ryunosuke Endo and Tachio Terauchi, "Reachability is Decidable for ATM-Typable Finitary PCF with Effect Handlers", Programming Languages and Systems, Lecture Notes in Computer Science, Springer, 2025, doi:10.1007/978-981-95-3585-9_4, arXiv:2508.12572v2, Section 2, Definition 1; Section 3.4, the definitions preceding Theorem 7; Appendix G, the simulation in the proof of Theorem 7.
