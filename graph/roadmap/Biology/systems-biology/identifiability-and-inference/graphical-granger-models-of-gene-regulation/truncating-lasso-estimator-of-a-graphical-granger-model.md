# Truncating lasso estimator of a graphical Granger model

**Model.** Let $X^1,\ldots,X^T$ be real $n\times p$ matrices, with $n,p>0$ and
$0\le d<T$. Rows index replicates, columns genes. The sampling setting is
independent replicates; the fit acts on the observed matrices, without a test
of independence. Write $y_i=X^T_i$ for the column of observations of gene
$i$ at time $T$ and $Z_{tj}=X^{T-t}_j$ for column $(t,j)$ of the lagged design $Z$,
where $1\le t\le d$ and $1\le i,j\le p$.

A network $B$ consists of $d$ real $p\times p$ matrices. Its order-$d$
autoregression with errors $e_i\in\mathbb R^n$ is

$$
y_i=Z B_i+e_i=\sum_{t=1}^d\sum_{j=1}^p X^{T-t}_j B^t_{ij}+e_i,
\qquad B_i=(B^t_{ij})_{t,j}.
$$

There is a Granger edge from gene $j$ to gene $i$ at lag $t$ exactly when
$B^t_{ij}\ne0$. Write $s_t(B)$ for the number of these edges over **all**
ordered pairs of genes, including self-lags.

**Objective.** Fix $\lambda>0$, $0\le\beta<1$, $M>1$ and finite nonnegative
weights $w^t_{ij}$. These may be supplied directly, in particular all one for
the ordinary lasso weights. For the adaptive option supply $\lambda_0>0$ and a
pilot network $\widetilde A$ whose row for each gene $i$ minimises the
[lasso objective](../../../../ComputerScience/machine-learning/supervised-learning/least-squares-ridge-and-lasso-regression/lasso.md)
on $Z,y_i$ with multiplier $n\lambda_0$. For a nonzero pilot entry
$a=\widetilde A^t_{ij}$ set $w^t_{ij}=\max(1,1/|a|)$. We interpret a zero entry
as an **infinite adaptive weight**: the corresponding coefficient must be zero.
Thus at lag $t$ the feasible rows for target $i$ are

$$
F_{ti}=\{x\in\mathbb R^p : \widetilde A^t_{ij}=0 \implies x_j=0 \text{ for every } j\}.
$$

At a forced zero the finite $w^t_{ij}$ in the loss below is any nonnegative
placeholder, since it multiplies zero on the feasible set. Without a pilot,
$F_{ti}=\mathbb R^p$.

For the current network $B$, put $c_t=p^2\beta/(T-t)$ and $\Psi^1(B)=1$.
For $2\le t\le d$, set $\Psi^t(B)=M$ if $s_{t-1}(B)<c_t$, and $1$ otherwise.
For target $i$ and real coefficients $\theta=(\theta^t_j)_{t,j}$ the loss is

$$
Q_i(B,\theta)=\frac{1}{n}\|y_i-Z\theta\|_2^2+
\lambda\sum_{t=1}^d\Psi^t(B)\sum_{j=1}^p w^t_{ij}|\theta^t_j|.
$$

**Run and output.** Fix an initial network with each row in its $F_{ti}$, a
permutation of the $d$ lags for each successive sweep and a deterministic rule
for selecting among ties. At a visit to lag $t$ in state $B$, restrict
$Q_i(B,\cdot)$ to $B_i$ with just the lag-$t$ row replaced by a variable
$x\in\mathbb R^p$. The rule takes $B,t,i$ and this restricted function and
returns a row. Every selected row must belong to $F_{ti}$ and minimise that
function over $F_{ti}$. Replace the whole lag matrix with these rows
simultaneously, then use the updated network at the next visit. With no lags
the network stays constant.

The estimate $A$ is the limit of this sequence of individual updates, required
to be stationary in the following block sense: at $B=A$ each current row
belongs to $F_{ti}$ and minimises its restricted function over $F_{ti}$.
The definition does not assert that every run has an output. Along with $A$
it records:

- the residuals $e_i$ in the model equation at $B=A$;
- the threshold order $\min(\{t-1:s_t(A)<c_t\}\cup\{d\})$;
- the largest occupied lag $\max(\{t:s_t(A)>0\}\cup\{0\})$.

The two order summaries are separate. The threshold order compares the count
at $t$ with $c_t$; the multiplier at $t>1$ compares the count at $t-1$ with
$c_t$.

## Remarks

The source's claims beyond the statement above. The truncation rationale is
that a sufficiently strong penalty suppresses later lags once the network
becomes sparse (Shojaie and Michailidis, §2.3, Eqs. (7)–(8) (not read; unverified)).
This is not a zero-coefficient guarantee for arbitrary data and $M>1$.

## Sources

- A. Shojaie and G. Michailidis, *Discovering graphical Granger causality using
  the truncating lasso penalty*, Bioinformatics (2010), PMCID PMC2935442,
  <https://doi.org/10.1093/bioinformatics/btq377>, §2.2, Eq. (6), §2.3,
  Eqs. (7)–(8), Algorithm 1 and Lemma 2.1 (not read; unverified).
  The zero-pilot convention, run choices, empty cases and distinction between
  the order summaries are made explicit here.
