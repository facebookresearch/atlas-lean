# Transitions into a terminated configuration

For policy `Γ`, marked IMP command `m`,
stores `s` and `t`, and an optional event, a running configuration can step to `.terminated t`
exactly when its command is `skip`, the event is `.terminate`, and the store is unchanged.
