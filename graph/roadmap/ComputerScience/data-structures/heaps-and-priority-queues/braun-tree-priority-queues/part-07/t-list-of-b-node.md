# T List Of B' node

Unfolding equation for `tListOfB'` on a Braun node:
   `tListOfB' (Node l a r) = 1 + tDelMin (Node l a r) + tListOfB' (delMin (Node l a r))`
   when `braun (Node l a r)`.
