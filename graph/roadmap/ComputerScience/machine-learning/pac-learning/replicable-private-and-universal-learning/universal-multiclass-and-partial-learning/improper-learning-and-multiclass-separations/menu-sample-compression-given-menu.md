# Sample compression given a finite label menu

Given a $p$-menu $\mu$ that covers a realizable sample $S$ of size $n$ for a class $\mathcal{H}$ of Natarajan dimension $d_N < \infty$, there exists an $n \to r_2$ sample compression scheme for $\mathcal{H}$ and $\mu$ of size $r_2 \le 10^3 d_N \log(p) \log(2 n)$.

Let $\mathcal{H} \subseteq \mathcal{Y}^{\mathcal{X}}$ be a multiclass hypothesis class with finite Natarajan dimension $d_N = \mathrm{Ndim}(\mathcal{H}) < \infty$, let $p \ge 2$ and $n \ge 1$ be integers, and let $\mu : \mathcal{X} \to \{A \subseteq \mathcal{Y} : |A| \le p\}$ be a $p$-menu. Then (Brukhim–Carmon–Dinur–Moran–Yehudayoff Lemma 40) there exists an $n \to r_2$ sample compression scheme $(\kappa_2, \rho_2)$ for $\mathcal{H}$ relative to $\mu$ with compression size

$$
r_2 \le 10^3 d_N \log(p) \log(2 n)
$$

such that for every $\mathcal{H}$-realizable sample $S = ((x_1, y_1), \dots, (x_n, y_n))$ with $y_i \in \mu(x_i)$ for all $i$, $\kappa_2(S)$ chooses at most $r_2$ examples $S''$ from $S$ whose reconstruction $h = \rho_2(S'')$ satisfies $h(x_i) = y_i$ for every $1 \le i \le n$.

Composing the list sample compression scheme of Lemma 39 (producing $\mu$ from $r_1$ examples) with Lemma 40 yields an $n \to r_1 + r_2$ sample compression scheme of size $\tilde{O}(d_{\mathrm{DS}}^{3/2} \log n)$ (Theorem 36), which via the compression generalization bound completes the sufficiency direction of the DS-dimension characterization.

## Depends on

- [Bounded-outdegree one-inclusion orientations for finite-Natarajan classes on bounded menus](natarajan-menu-one-inclusion-orientation.md)
- [List sample compression with bounded menus from a finite-DS list learner](menu-compression-from-list-learner.md)

## Proof depends on

- [Bounded-outdegree one-inclusion orientations for finite-Natarajan classes on bounded menus](natarajan-menu-one-inclusion-orientation.md)
- [Generalization bound for sample compression schemes](../../../../generalization-bounds-and-concentration/generalization-bound-for-sample-compression-schemes.md)

## Sources

- N. Brukhim, D. Carmon, I. Dinur, S. Moran, and A. Yehudayoff, *A characterization of multiclass learnability*, Proceedings of the 63rd IEEE Annual Symposium on Foundations of Computer Science (FOCS 2022), 943–955, Theorem 36 and Lemma 40. <https://doi.org/10.1109/FOCS54457.2022.00093>
