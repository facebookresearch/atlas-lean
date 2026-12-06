# Tracking Cost

For a control `u`, desired state `desired`, and penalty `lam`, the tracking cost is
`‖S u - desired‖ ^ 2 / 2 + lam * ‖u‖ ^ 2 / 2`, where `S` is the control-to-state map.
