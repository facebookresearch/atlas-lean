# Braun sift Down arg

If `Node l c r` is `braun` and `delLeft l = some (y, l')`, then the
   node `Node r y l'` built by `delMin`'s sift-down step is `braun`.
   Used in `braun_delMin` and `heap_delMin`.
