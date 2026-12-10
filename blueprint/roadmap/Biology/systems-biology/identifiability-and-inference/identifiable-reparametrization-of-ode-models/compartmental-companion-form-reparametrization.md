# Compartmental companion-form reparametrization

This page concerns a linear compartmental model without inputs whose only output is the first compartment. It asks whether a change of states built from the observability matrix rewrites the model in companion form, and whether that rewritten model is identifiable.

**Setting.** A linear compartmental model $\bar x'=A\bar x$, $y=x_1$ has states $\bar x=(x_1,\dots,x_n)$, one per compartment, and an $n\times n$ matrix $A=(a_{ij})$ of parameters. Its directed graph has the compartments $1,\dots,n$ as vertices and an edge $j\to i$ for each direct flow from compartment $j$ to compartment $i$, whose rate is $a_{ij}$. A *leak* is a compartment $i$ from which material leaves the system at a rate $a_{0i}$, which enters the diagonal entry $a_{ii}$. The graph is *strongly connected* if a directed path leads from every compartment to every other.

For $k\ge 1$, $p^{(k)}_{1j}$ is the sum over all directed paths of length $k$ from compartment $j$ to compartment $1$ of the products of the corresponding entries of $A$: $p^{(k)}_{1j}=\sum a_{1i_1}a_{i_1i_2}\cdots a_{i_{k-1}j}$ over all $i_1,\dots,i_{k-1}\in\{1,\dots,n\}$, which is the $(1,j)$ entry of $A^k$. $C=(1,0,\dots,0)$ is the row with $y=C\bar x$. The characteristic polynomial of $A$ is $\det(\lambda I-A)=\lambda^n+c_{n-1}\lambda^{n-1}+\dots+c_1\lambda+c_0$.

The *input-output (IO) equations* of a model are the differential polynomial relations among its outputs and their derivatives obtained by eliminating the states. A model is *globally IO-identifiable* if each of its parameters is determined uniquely by the coefficients of its IO-equations. It is *globally identifiable* if its parameters are determined uniquely by its input-output data.

**Theorem.** Let $\bar x'=A\bar x$, $y=x_1$, where the directed graph of $A$ is strongly connected and has at least one leak. With $p^{(k)}_{1j}$ the sum over all directed paths of length $k$ from compartment $j$ to compartment $1$ of the products of the corresponding entries of $A$, set $X_1=x_1$ and $X_i=\sum_{j=1}^n p^{(i-1)}_{1j}x_j$ for $i=2,\dots,n$; equivalently $\bar X=P\bar x$ with $P$ the observability matrix with rows $C,CA,\dots,CA^{n-1}$. Then

$$X_1'=X_2,\ \dots,\ X_{n-1}'=X_n,\qquad X_n'=-c_0X_1-c_1X_2-\dots-c_{n-1}X_n,\qquad y=X_1,$$

where $c_0,\dots,c_{n-1}$ are the non-leading coefficients of the characteristic polynomial of $A$. This system is globally IO-identifiable (hence globally identifiable).

## Expansion

For linear single-output models the successive output derivatives are $CA^{k}\bar x$, so taking them as states yields the companion (observable canonical) form, whose only parameters are the characteristic-polynomial coefficients; these are exactly the coefficients of the IO-equation $y^{(n)}+c_{n-1}y^{(n-1)}+\dots+c_0y=0$ and are therefore globally identifiable.

## Sources

- N. Meshkat, A. Ovchinnikov, T. Scanlon, "Algorithm to find new identifiable reparametrizations of parametric rational ODE models", *IEEE Transactions on Automatic Control* 70(10) (2025), 6688–6703, Theorem 3 (Section V), <https://doi.org/10.1109/tac.2025.3565058> (preprint arXiv:2310.03057).
