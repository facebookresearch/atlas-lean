# Productive input-output matrix

A nonnegative square input-output matrix is productive when some nonnegative activity vector yields strictly positive net output of every good; this is the basic viability condition of the open Leontief model.

**Setting.** Fix $n\ge 1$ goods, each produced by one sector. The input-output matrix $A=(a_{ij})\in\mathbb{R}^{n\times n}$ has entries $a_{ij}\ge 0$, the amount of good $i$ used to produce one unit of good $j$. For $x,y\in\mathbb{R}^n$ write $x\ge y$ if $x_i\ge y_i$ for all $i$, and $x\gg y$ if $x_i>y_i$ for all $i$. An activity vector $x\ge 0$ has net output $(I-A)x$, and $\rho(A)$ is the spectral radius of $A$.

**Definition (Productive input-output matrix).** The matrix $A\ge 0$ is productive if there is $x\ge 0$ with

$$
x\gg Ax,\qquad\text{equivalently}\qquad (I-A)x\gg 0.
$$

Any such $x$ satisfies $x\gg 0$, because $Ax\ge 0$. The Leontief system for a final demand $d\ge 0$ is $(I-A)x=d$ with $x\ge 0$. The matrix $A$ is indecomposable (irreducible) if for all distinct $i,j\in\{1,\dots,n\}$ there is a chain $i=k_0,k_1,\dots,k_r=j$ with $a_{k_tk_{t+1}}>0$ for $0\le t<r$; for $n=1$ this condition is vacuous.

**Remarks.** The zero matrix is productive, while the $1\times 1$ matrix $(1)$ is not. Productivity is equivalent to $\rho(A)<1$, to invertibility of $I-A$ with $(I-A)^{-1}\ge 0$, and to positivity of all leading principal minors of $I-A$; these equivalences form the Hawkins-Simon theorem.

## Depends on

None.

## Proof depends on

None.

## Sources

- Hawkins, D. and Simon, H. A. (1949). [Note: some conditions of macroeconomic stability, *Econometrica* 17, 245-248](https://doi.org/10.2307/1905526).
- Solow, R. (1952). [On the structure of linear models, *Econometrica* 20, 29-46](https://doi.org/10.2307/1907805).
