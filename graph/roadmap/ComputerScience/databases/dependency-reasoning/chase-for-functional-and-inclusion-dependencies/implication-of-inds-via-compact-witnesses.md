# Implication of inclusion dependencies via compact witnesses

For an inclusion dependency $\sigma' = R'[\alpha] \subseteq P'[\beta]$ and a tuple of variables $\bar x$, let
$\mathrm{new}_\star(\sigma', \bar x)$ be $\mathrm{new}(\sigma', \bar x)$ with every fresh variable introduced by that step replaced by one placeholder
variable $\star$ that does not occur in the seed atom $R(x_1, \dots, x_{\mathrm{ar}(R)})$; copied terms are kept. For $\sigma = R[i_1, \dots, i_k] \subseteq P[j_1, \dots, j_k]$ and a set $\Sigma$ of inclusion dependencies, every member of
$\Sigma$ of arity at least $1$ as on the [chase page](the-chase-for-inclusion-dependencies.md), a
*witness* of $\sigma$ relative to $\Sigma$ is a sequence of atoms $R_1(\bar x_1), \dots, R_n(\bar x_n)$, $n \ge 1$, such that
$R_1(\bar x_1)$ is the atom $R(x_1, \dots, x_{\mathrm{ar}(R)})$ of distinct variables (the single atom of $S_\sigma$), each $R_i(\bar x_i)$ with $i \ge 2$ differs
from $R_{i-1}(\bar x_{i-1})$ and equals $\mathrm{new}_\star(\sigma_i, \bar x_{i-1})$ for some $\sigma_i \in \Sigma$ whose left-hand relation
is $R_{i-1}$, $R_n = P$, and $\pi_{(i_1, \dots, i_k)}(\bar x_1) = \pi_{(j_1, \dots, j_k)}(\bar x_n)$. The condition that
each atom differs from the one before it is added by the formalization; the source's witnesses have none.

**Lemma.** For the result $\mathrm{Chase}(S_\sigma, \Sigma)$ of every finite and of every infinite chase sequence of $S_\sigma$
under $\Sigma$, $\mathrm{Chase}(S_\sigma, \Sigma) \models \sigma$ if and only if there is a witness of $\sigma$ relative to $\Sigma$.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community/blob/fa6210bfde63ec9408aebd2dd95c2e35af4edb40/pdm-public.pdf>, definitions of $\mathrm{new}_\star$ and of witnesses (p. 83) and Lemma 11.13 (p. 84).
