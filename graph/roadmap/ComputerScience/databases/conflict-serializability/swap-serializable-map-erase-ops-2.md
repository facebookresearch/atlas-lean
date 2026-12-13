# Strict two-phase locking theorem for histories

If a locked schedule is covered by
locks, legal and strict two-phase (exclusive locks released only after the transaction's last
read or write; there are no commit or abort actions), its erased reads and writes form a
swap-serializable history, with no hypothesis on repeated operations.
