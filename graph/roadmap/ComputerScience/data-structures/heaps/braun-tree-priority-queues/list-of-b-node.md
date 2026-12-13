# List Of B' node

Unfolding equation for `listOfB'` on a Braun node:
   `listOfB' (Node l a r) = a :: listOfB' (delMin (Node l a r))`
   when `braun (Node l a r)`.
