# Horizontal scaling from an average metric

A replica controller can convert an average per-replica load into a target replica count by multiplying the current count by the ratio of measured load to desired load and rounding upward.

For a positive current count $n$, a measured average $a\ge0$ and a positive target $t$ expressed in the same units, the basic Kubernetes horizontal-autoscaling recommendation is

$$
n_{\mathrm{raw}}=\left\lceil n\frac{a}{t}\right\rceil.
$$

For four replicas at twice the target the raw recommendation is eight; at one half of the target it is two. This formula is not an assertion that the new count will be deployed. The controller applies a tolerance around ratio one, deals separately with missing measurements and pod readiness, and respects stabilization behavior, configured scaling limits, and minimum and maximum replica counts. No conclusion about convergence follows without a model of the workload and feedback delays.

## Depends on

None.

## Proof depends on

None.

## Sources

- Kubernetes documentation, version 1.32, [Horizontal Pod Autoscaling](https://v1-32.docs.kubernetes.io/docs/tasks/run-application/horizontal-pod-autoscale/), “Algorithm details” and “Configurable scaling behavior”.
