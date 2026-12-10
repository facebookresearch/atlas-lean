# Block Marker Step

The `K × K` mixed-model block update for one marker:
$b \mapsto (W^\top R^{-1} W + G^{-1})^{-1} (W^\top R^{-1} r + W^\top R^{-1} W b)$, the form of
equation (40) of Xavier, Runcie and Habier (2024), with $W$ the marker's environment design.
Here `R` is the response-error covariance and `G` the environment-effect covariance;
`r` is the current residual and `b` the current marker-effect vector.
