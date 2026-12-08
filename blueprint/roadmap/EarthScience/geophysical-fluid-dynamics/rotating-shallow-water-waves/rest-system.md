# Linearized rotating shallow-water equations about rest

The linearized rotating
shallow-water equations about rest at depth `H`, with $f(y)=f_0+\beta y$: at every $(t,x,y)$ the
time slices of `u`, `v` and `η` have derivatives $f(y)v-g\,\partial_x\eta$,
$-f(y)u-g\,\partial_y\eta$ and $-H(\partial_xu+\partial_yv)$ (as `HasDerivAt` statements), where
$\partial_x$, $\partial_y$ are `partialX`, `partialY`.
