# Spatial gradient of a vector-valued field

For $w : \mathbb R^d \to \mathbb R^n$,
$(\nabla w)_{ik}(x) = \partial_k w_i(x)$, where $\partial_k$ is the coordinate partial derivative
`MetaMathlibExt.partialDeriv` ($0$ where the coordinate slice is not differentiable).

## Sources

- H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018), arXiv:1701.06656v1, the notation $\nabla\varphi = (\partial_{x_k}\varphi_i)$ after Eq. (2.18).
