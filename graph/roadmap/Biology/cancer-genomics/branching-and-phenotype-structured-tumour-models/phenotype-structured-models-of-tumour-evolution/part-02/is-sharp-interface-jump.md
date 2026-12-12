# Multiphase sharp-interface conditions

At a point of the interface between phase $i$
(side `lo`, where $\varphi = e_i$) and phase $j$ (side `hi`, where $\varphi = e_j$), with unit
normal $\nu$ pointing from phase $i$ into phase $j$, normal velocity $\mathcal V$, mean curvature
$\kappa$, constants $\beta$, $\gamma$, chemical energy $N$ and mobility tensors $C$, $D$; jumps
are $[f] = f_{\mathrm{hi}} - f_{\mathrm{lo}}$, $e_l$ is `Pi.single l 1`, and
$\mathbb P\mu \cdot e_j = (\mathbb P\mu)_j$:

* $[v] \cdot \nu = 0$ and $[p] = \beta \gamma \kappa$;
* $[\mathbb P\mu] = 0$ and $[N_{,\sigma}(\varphi, \sigma)] = 0$;
* $\beta \gamma \kappa = [\mathbb P\mu \cdot \varphi - N(\varphi, \sigma) +
  \sigma \cdot N_{,\sigma}(\varphi, \sigma)]$;
* $(-\mathcal V + v_{\mathrm{lo}} \cdot \nu)(e_j - e_i)
  = [C(\varphi, \sigma)\nabla(\mathbb P\mu)]\,\nu$;
* $(-\mathcal V + v_{\mathrm{lo}} \cdot \nu)[\sigma] = [D(\varphi, \sigma)\nabla N_{,\sigma}]\,\nu$.

## Sources

- H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018), arXiv:1701.06656v1, Eqs. (3.36a)–(3.36f).
