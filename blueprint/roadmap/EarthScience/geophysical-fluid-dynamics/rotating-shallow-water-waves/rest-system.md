# Linearized rotating shallow-water equations about rest

The linearized rotating
shallow-water equations about rest at depth `H`, for gravity $g$ and Coriolis parameters $f_0$ and
$\beta$, with $f(y)=f_0+\beta y$: for the surface elevation `η` and the eastward and northward
velocities `u` and `v` (plane fields), at every $(t,x,y)$ the time slices of `u`, `v` and `η` have
derivatives $f(y)v-g\,\partial_x\eta$, $-f(y)u-g\,\partial_y\eta$ and $-H(\partial_xu+\partial_yv)$
(as `HasDerivAt` statements), where $\partial_x$, $\partial_y$ are `partialX`, `partialY`.
