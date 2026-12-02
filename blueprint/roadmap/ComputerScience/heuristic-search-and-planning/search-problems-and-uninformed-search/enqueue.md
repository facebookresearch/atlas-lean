# Admit a child to the frontier

With decidable state equality, tree mode appends the
child and clears the table. Graph mode consults the first table entry for the child's state. An
equal or higher cost leaves the frontier unchanged. Otherwise the new cost replaces all table
entries for that state at the front of the table. If the state was closed and reopening is disabled,
it stays closed and the open list is unchanged; otherwise all old open nodes for that state are
removed and the child is appended with its table entry marked open.
