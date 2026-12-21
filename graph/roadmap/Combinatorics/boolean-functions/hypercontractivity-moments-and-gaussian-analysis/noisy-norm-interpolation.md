# A noisy cube score interpolates between its two second norms

Let $q\ge2$ be finite and $r,\lambda\in[0,1]$ with $r^\lambda\le1/\sqrt{q-1}$. For a real
score $f$ on uniform bits, the $q$-norm of $T_r f$ is at most
$\lVert T_r f\rVert_2^{1-\lambda}\lVert f\rVert_2^\lambda$. The noise operator independently
correlates each bit with its original value by $r$. Zeroth powers are one, including at zero.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 9.22, p. 273, which asks for the two-factor strengthening of (2,q) hypercontractivity. The finite-real-q cube inequality, with endpoint weights interpreted by real powers, is proved here.
