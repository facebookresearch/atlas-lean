# Liveness before a loop

An identifier is live before a loop exactly when it occurs in the
guard, is live out, or is live before the body with the same live-out set.
