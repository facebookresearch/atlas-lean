# Shallow-layer reductions and geostrophic adjustment

In a homogeneous layer over a flat bed, let the horizontal velocity $(u,v)$ and surface
displacement $\eta$ solve the linear shallow-water equations about rest. Assume $C^2$
fields on an open horizontal region and a time interval about zero, with constant gravity
$g>0$, rest depth $H>0$ and Coriolis parameter $f\ne 0$. The initial anomaly
$Q_0=(v_x-u_y-f\eta/H)|_{t=0}$ forces the height equation:

$$
\eta_{tt}+(f^2-gH\Delta)\eta=-HfQ_0,
$$

where $\Delta$ is the horizontal Laplacian. A steady solution with this anomaly obeys
the time-independent equation, with velocity $(-g\eta_y/f,g\eta_x/f)$.

## Idea

A map of the initial surface alone misses the initial spin of the water. The
[linear potential vorticity anomaly](../../shallow-water-potential-vorticity/linear-pv-anomaly.md)
records both. Its value stays fixed at each location even as waves pass. In a steady
state, the slope of the surface gives the current through the
[geostrophic streamfunction](../../geostrophic-balance/pressure-streamfunction.md).

## Statements

- [The height equation forced by initial potential vorticity](pv-forced-height.md)
- [Columnar motion in a homogeneous hydrostatic layer](columnar-motion.md) explains when one horizontal velocity per column suffices.
- [Reduced gravity at a shallow interface](reduced-gravity-interface.md) identifies the restoring force when the moving layer lies beneath a lighter fluid.
