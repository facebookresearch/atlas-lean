# The final adaptation premise fails for two shared assignments

Let $p_1,p_2,q_1,q_2$ be first-order assertions interpreted over the standard integers. Suppose the two local partial-correctness triples $\{p_1\}\,x:=x+2\,\{q_1\}$ and $\{p_2\}\,x:=0\,\{q_2\}$ are valid. Suppose also that the two interference checks $\{p_1\land p_2\}\,x:=0\,\{p_1\}$ and $\{p_1\land q_2\}\,x:=x+2\,\{q_2\}$ are valid. Here validity of an assignment triple means that every integer valuation satisfying its precondition satisfies its postcondition after the assignment updates $x$ and leaves the other variables unchanged.

Let $\bar z$ list, without repetition, the variables occurring free in at least one of the four assertions other than $x$. Let $y$ be distinct from $x$ and absent from all four assertions, and write $[x:=y]$ for capture-avoiding substitution for the free occurrences of $x$. Quantification over an empty list does nothing. Then the assertion

$$
\forall y\,\Bigl(\bigl(\forall\bar z\,((p_1\land p_2)\to(q_1\land q_2)[x:=y])\bigr)\to(y=0\lor y=2)\Bigr)
$$

is not true under every integer valuation of its free variables. This is the assertion required by one application of Olderog's adaptation rule to change the precondition $p_1\land p_2$ to $\mathrm{true}$ and the postcondition $q_1\land q_2$ to $x=0\lor x=2$ for the parallel program $[x:=x+2\parallel x:=0]$.

## Depends on

- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Proof depends on

None.

## Sources

- S. de Gouw and J. Rot, "Effectively eliminating auxiliaries", in Theory and Practice of Formal Methods: Essays Dedicated to Frank de Boer on the Occasion of His 60th Birthday, LNCS 9660, Springer (2016), pp. 226–241, doi:10.1007/978-3-319-30734-3_16; author copy, Section 6, proof of Theorem 5, displayed OLD instance after equation (11), equation (12), and steps 1–15.
