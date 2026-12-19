# Hinge and zero-one loss have proportional divergence generators

**Lemma (Nguyen–Wainwright–Jordan, Section 2.1.1, p. 884).** For a real margin $\alpha$, let $\phi_{01}(\alpha)=\mathbf{1}_{\{\alpha\le 0\}}$ and $\phi_{\mathrm{h}}(\alpha)=\max\{0,1-\alpha\}$. For either loss $\phi$, write $f_\phi(u)=-\inf_{\alpha\in\mathbb R}\bigl(u\phi(\alpha)+\phi(-\alpha)\bigr)$ for its divergence generator at $u\ge 0$. Then

$$
f_{\phi_{\mathrm{h}}}(u)=2f_{\phi_{01}}(u)=-2\min\{u,1\}\qquad(u\ge 0).
$$

## Depends on

- [Optimal conditional surrogate risk](../../supervised-learning/classification-calibrated-losses/opt-risk.md)

## Sources

- X. Nguyen, M. J. Wainwright and M. I. Jordan, *On surrogate loss functions and f-divergences*, Annals of Statistics 37(2) (2009), Section 2, equation (6), p. 882, and Section 2.1.1, p. 884. <https://doi.org/10.1214/08-AOS595>
