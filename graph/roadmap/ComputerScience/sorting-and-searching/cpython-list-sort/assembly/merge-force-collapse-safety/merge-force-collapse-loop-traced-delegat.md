# Merge Force Collapse Loop Traced delegated failure regression

Concrete delegated-failure regression: selection succeeds, `merge_at`
records both pending reads, and its nonpositive-run guard rejects the call.
The failure retains those events and does not masquerade as fuel exhaustion.
