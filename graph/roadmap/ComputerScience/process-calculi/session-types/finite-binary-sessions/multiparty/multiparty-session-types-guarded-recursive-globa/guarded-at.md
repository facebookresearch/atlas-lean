# Guarded At

Own-binder guard check. `entered` counts the binders entered since the last action or
choice prefix: an action or a choice resets it to zero, `mu` raises it, and `var index` passes
exactly when `entered ≤ index`, that is when its own binder lies outside that run. This
constrains every bound occurrence; a free variable has an index at least the number of
enclosing binders, so it always passes `guardedAt 0` (`Closed` excludes it).
