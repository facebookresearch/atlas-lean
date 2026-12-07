# Guarded

Every bound occurrence of a variable is guarded by an action or choice prefix strictly
inside its own binder. Free variables always pass `guardedAt 0`; `Closed` excludes them.
