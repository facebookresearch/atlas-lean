# Inputs of the incremental guaranteed distance decoding problem

Let $\gamma$ be a real
number and let $\phi$ be a lattice function, here any real-valued function on the
$\mathbb{Z}$-submodules of $\mathbb{R}^n$. An input of $\mathrm{IncGDD}^{\phi}_{\gamma,g}$, for any
$g$, consists of four parts:

* a basis $b$ of $\mathbb{R}^n$, with the Euclidean norm, generating the lattice
  $L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$;
* a target $t \in \mathbb{R}^n$;
* a family $S = (s_1, \dots, s_n)$ of vectors of $L$ that are linearly independent over
  $\mathbb{R}$;
* a real number $r$ with $r > \gamma\,\phi(L)$.

## Sources

- D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian Measures*, SIAM Journal on Computing 37(1), 2007, Definition 5.6 (numbered as in the authors' version of December 14, 2005).
