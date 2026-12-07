# Dispatcher Trap Entry

Dispatcher entry through the shared trap PSW: cell 1 holds the shared
supervisor entry encoding, traps land on the entry PSW (via the codec law)
at the dispatcher entry, and the dispatcher run keeps proper prefixes in
supervisor mode with a final user-mode return.
