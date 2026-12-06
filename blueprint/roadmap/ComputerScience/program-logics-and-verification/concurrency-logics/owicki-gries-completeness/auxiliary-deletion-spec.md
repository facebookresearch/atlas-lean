# Defining equations of auxiliary-assignment deletion `S_A`

Assignments to variables
of `A` disappear; every guard and every other assignment is kept verbatim; deletion
recurses into both branches of conditionals, loop bodies, `await` bodies and both
components of parallel composition. A sequence drops a side emptied by deletion and
becomes `skip` only when both sides are emptied.
