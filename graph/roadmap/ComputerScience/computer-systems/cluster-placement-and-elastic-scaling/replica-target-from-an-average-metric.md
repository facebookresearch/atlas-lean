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

- Kubernetes documentation for version 1.32, "Horizontal Pod Autoscaling", source file `content/en/docs/tasks/run-application/horizontal-pod-autoscale.md` of the `kubernetes/website` repository on its `release-1.32` branch, pinned at commit 399e9adaf04e5e10b118a7c4673ff812f6d0d0c8 (the branch's last change to this file, 18 February 2025): <https://github.com/kubernetes/website/blob/399e9adaf04e5e10b118a7c4673ff812f6d0d0c8/content/en/docs/tasks/run-application/horizontal-pod-autoscale.md>. Section "How does a HorizontalPodAutoscaler work?" (scaling down only above the configured minimum); section "Algorithm details": the formula $desiredReplicas = \lceil currentReplicas \times currentMetricValue / desiredMetricValue \rceil$, the `200m`/`100m` doubling and `50m` halving example, the tolerance (0.1 by default), missing metrics and not-yet-ready Pods, the largest recommendation over several metrics, and the downscale stabilization window; section "Scaling on multiple metrics" (the configured overall maximum); section "Configurable scaling behavior": stabilization windows, scaling policies and the minimum allowed replicas.
