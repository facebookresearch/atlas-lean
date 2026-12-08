# Restarts

`Restarts r s d'` holds when running the recovery command `r` from disk `s` ends by
terminating in `d'` after crashing and being restarted after reboot any number of times:
either `r` terminates directly, or one of its executions crashes and the restart chain
continues from the post-crash disk. Only `r` runs here; the main command is never rerun.
