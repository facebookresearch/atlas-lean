# Binary gate networks and unstable variables

In the binary case of the gate network model, take $n$ inputs and $m$ gate outputs, with $n,m\ge 1$. Write $B=\{0,1\}$, $X=\{X_1,\ldots,X_n\}$ for the input variables and $S=\{s_1,\ldots,s_m\}$ for the state variables, one per gate output. As this page's own convention, the inputs and state variables are distinct.

Write the network data as $(B,X,S,(F_i)_{i=1}^m,E)$, displaying explicitly the **excitation** $F_i:B^n\times B^m\to B$ associated with each $s_i$. This is the gate's Boolean function evaluated on the variables that feed it, ignoring the other coordinates. The edge relation $E\subseteq (X\times S)\cup(S\times S)$ records only the dependencies of these functions: $(v,s_i)\in E$ exactly when $F_i$ depends on $v$. There is no acyclicity condition.

A **state** $b\in B^m$ records the current gate outputs. A **total state** $(a,b)$ also records the input $a\in B^n$. The unstable variables in it are

$$
U(a,b)=\{s_i\in S:b_i\ne F_i(a,b)\}.
$$

The total state is **stable** when this set is empty.

## Depends on

- [Binary relation as a set of ordered pairs](../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)

## Proof depends on

None.

## Sources

- J. Brzozowski and M. Gheorghiu, [*Simulation of Gate Circuits in the Algebra of Transients*](https://plg.uwaterloo.ca/ftp/maveric/reports/All-reports/03_Tours_B_G.pdf), CIAA 2002, revised papers, LNCS 2608 (2003), §2, authors' PDF pp. 1–2: indexing and gate outputs, Definition 1 for the network and its edges, and the paragraphs after Example 1 for total states, excitations and stability. The value domain here is the binary one used in §3.
